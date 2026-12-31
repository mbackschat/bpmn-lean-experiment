#!/usr/bin/env bash

set -eu

# A hosted run takes most of an hour, so it reports every independent failure and not only the first (owner,
# 2026-12-27): once what the later commands need is there, a failing command is named and the stage goes on; the script
# ends red. What later commands need, the builds above all, still ends the run at once.
verify_failed=0
collect_failures() {
  set +e -E
  trap 'verify_failed=1; echo "::error title=verify::failed: $BASH_COMMAND"' ERR
}

project_root=$(git rev-parse --show-toplevel)
cd "$project_root"

representative_bpmn_path="scenarios/user-task-discovery-completion/process.bpmn"
timer_start_bpmn_path="packages/bpmn-source/test/fixtures/timer-start-event.bpmn"
configured_task_bpmn_path="packages/bpmn-source/test/fixtures/configured-task.bpmn"
activity_boundary_message_bpmn_path="scenarios/activity-boundary-message/process.bpmn"

verify_common() {
  ./scripts/doctor.sh verify
  collect_failures
  ./scripts/pnpm.sh run test:infrastructure
  ./scripts/validate-bpmn-xml.sh \
    "$representative_bpmn_path" \
    "$timer_start_bpmn_path" \
    "$configured_task_bpmn_path" \
    "$activity_boundary_message_bpmn_path"
  # Every registered scenario model is XSD-valid; an open-row witness may probe an invalid document on purpose.
  find scenarios -name '*.bpmn' -not -path 'scenarios/open-rows/*' -print | sort | xargs ./scripts/validate-bpmn-xml.sh
}

verify_lean_library() {
  set -e
  ./scripts/lake.sh build Kernel kernelRun
  collect_failures
  # Guards 1 and 2 of the kernel rewrite proposal read the built kernel's environment, after the self-test shows the
  # scan rejects a seeded direct use of each kind (guard 23).
  ./scripts/lake.sh run scripts/kernel-dispatch.lean --self-test
  ./scripts/lake.sh run scripts/kernel-dispatch.lean
  # Guards 17, 18 and 19 read it too; each self-test first shows its scan rejects its seeded violations (guard 23).
  ./scripts/lake.sh run scripts/kernel-effects.lean --self-test
  ./scripts/lake.sh run scripts/kernel-effects.lean
  # Guard 6's KD8 proof estate (pairwise statements, ghost premises), likewise after its self-test.
  ./scripts/lake.sh run scripts/kernel-proof-estate.lean --self-test
  ./scripts/lake.sh run scripts/kernel-proof-estate.lean
  ./scripts/lake.sh run scripts/kernel-liveness.lean --self-test
  ./scripts/lake.sh run scripts/kernel-liveness.lean
  # DC29's field table against the state's structures, after its self-test.
  ./scripts/lake.sh run scripts/kernel-fields.lean --self-test
  ./scripts/lake.sh run scripts/kernel-fields.lean
  # Guard 6's axiom check of every Laws and Proofs theorem, after its self-test. It stays here, in the lane that already
  # owns the library build, so guard 15's clean-build measurement in `verify_lean_clean` never includes it.
  ./scripts/lake.sh run scripts/kernel-axioms.lean --self-test
  ./scripts/lake.sh run scripts/kernel-axioms.lean
  # Each premise a proof takes from a module outside its import cap or cone, composed with its discharge; the file's
  # seeded population and premise checks run with it.
  ./scripts/lake.sh env lean scripts/kernel-compositions.lean
}

# The integration lane restores this stage's output, so it builds every native driver a package test runs.
verify_lean_checks() {
  ./scripts/lake.sh build kernelRun
  node scripts/kernel-dispatch-proof.ts
}

# One reading of guard 15's clean build. It builds a fresh clone of HEAD, so it never touches this checkout and needs no
# library output. A reference build timed first on the same runner turns its timings into seconds on the reference runner.
verify_lean_clean() {
  KERNEL_BUILD_REFERENCE_CPU=$(node scripts/kernel-build-budget.ts calibrate)
  export KERNEL_BUILD_REFERENCE_CPU
  node scripts/kernel-build-budget.ts clean
}

# Guard 15's edits and guard 22's growth probe, timed on this checkout's built `.lake` copied into a clone of HEAD, so
# it runs after `verify_lean_library`; the hosted job restores that job's output. Beside a clean build they held one job
# past 70% of its 10 minutes once the clean build neared its 300 s bound (Verify run 50432487873, 2026-12-19).
verify_lean_increments() {
  KERNEL_BUILD_REFERENCE_CPU=$(node scripts/kernel-build-budget.ts calibrate)
  export KERNEL_BUILD_REFERENCE_CPU
  node scripts/kernel-build-budget.ts increments
}

# Guard 15 bounds the mean of two calibrated clean builds, as hosted `verify_lean_bound` does over its two clean-build
# jobs; one lane run alone bounds its own reading.
verify_lean_measured() {
  set -e
  KERNEL_BUILD_CLEAN_RECORD=$(mktemp)
  export KERNEL_BUILD_CLEAN_RECORD
  verify_lean_checks
  verify_lean_clean
  verify_lean_clean
  verify_lean_increments
  node scripts/kernel-build-budget.ts bound $(cat "$KERNEL_BUILD_CLEAN_RECORD")
  rm -f "$KERNEL_BUILD_CLEAN_RECORD"
  unset KERNEL_BUILD_CLEAN_RECORD
}

# The one TypeScript build of the runtime and differential lanes; `all` builds once, in the runtime lane.
build_verification_typescript() {
  set -e
  ./scripts/pnpm.sh run build:verification-typescript
  # The Temporal and integration jobs restore this build, whatever the runtime job's own tests answer.
  if [ -n "${GITHUB_OUTPUT:-}" ]; then echo "built=true" >> "$GITHUB_OUTPUT"; fi
}

verify_runtime() {
  build_verification_typescript
  collect_failures
  ./scripts/pnpm.sh run test:kernel
  ./scripts/pnpm.sh run test:temporal-host
  # Guard 15's TypeScript bounds need node_modules, which only this lane installs. Its timings are read on the reference
  # runner, as the Lean lanes' are: a raw reading failed on a runner twice as slow over unchanged tests (Verify run
  # 48339039922).
  KERNEL_BUILD_REFERENCE_CPU=$(node scripts/kernel-build-budget.ts calibrate)
  export KERNEL_BUILD_REFERENCE_CPU
  node scripts/kernel-build-budget.ts typescript
  ./scripts/pnpm.sh run test:bpmn-source:built
}

# The live CIB Seven engine against the retained evidence, in a hosted job of its own: inside the runtime lane it took 5
# to 6 of that job's 14 to 15 minutes, past 70% of its limit on a slower runner (Verify runs 52139864943 and 52147621573,
# 2026-12-27). It reads no TypeScript build and no Lean output.
verify_cib_oracle() {
  ./scripts/test-cibseven-oracle.sh
}

# The differential suite has its own hosted job: inside the runtime lane it took 10 of that job's 18-20 minutes against
# its 20-minute limit (Verify runs 47607848918-47616223239, 2026-12-06), and a job past about 70% of its limit is split,
# never given a larger one (ENGINEERING-POLICY.md). It reads no Lean, Java or external-source output.
verify_differential() {
  ./scripts/pnpm.sh run test:differential:built
}

# The metamorphic and build-equivalence contracts (`*.invariance-test.ts`) split from `differential`: the two
# held that job at 656 s of its 20 minutes, 806 s on a slower runner (Verify run 48639758713).
verify_differential_invariance() {
  ./scripts/pnpm.sh run test:differential-invariance:built
}

# The schedule oracle's seeded hunt, its own hosted slice; `all` leaves it out, since `differential` already runs its
# fixed rows and seed, and the hunt's value is a seed no earlier run drew.
verify_schedule_oracle() {
  ./scripts/pnpm.sh run test:schedule-oracle:hosted:built
}

# Every hosted lane runs before the stage fails, so one lane's failure never hides another's witnesses.
verify_temporal() {
  temporal_status=0
  ./scripts/pnpm.sh run test:temporal-host:hosted:built || temporal_status=1
  ./scripts/pnpm.sh run test:engine-api:hosted:built || temporal_status=1
  return "$temporal_status"
}

# What the host holds and refuses at its limits, split from its other suites: together they held the job at 651 s of its
# 15 minutes, 280 s of them these (Verify run 52281251816).
verify_temporal_capacity() {
  ./scripts/pnpm.sh run test:temporal-capacity:hosted:built
}

# What Temporal repeats for good, a Run that fails its Workflow Task, and how the host tells it: these wait for Temporal's own
# repeats. Split from the host's other suites: together they held the job at 645 s of its 15 minutes, 182 s of them these
# (Verify run 52341077402). A release that refuses the program of a running instance belongs here too: until a Worker that takes
# it gets the Task, the attempt before must run out.
verify_temporal_failing() {
  ./scripts/pnpm.sh run test:temporal-failing:hosted:built
}

# An instance or an ingress that gives no answer, and what the others and the operator get meanwhile: these wait for calls to run
# out. Split from the failing ones: together they held the job at 636 s of its 15 minutes, 314 s of them these (Verify run
# 53006501691).
verify_temporal_silent() {
  ./scripts/pnpm.sh run test:temporal-silent:hosted:built
}

# That a Worker rebuilds one instance at a time, and that nothing is lost meanwhile: these let a Worker go and wait until its queue
# is handed back. Split from the capacity suite, whose job they would hold near 12 of its 15 minutes (calculated 2026-12-31).
verify_temporal_rebuild() {
  ./scripts/pnpm.sh run test:temporal-rebuild:hosted:built
}

# The kernel's results against the real host's, over every scenario, split from the host's own suites: the two held the
# job at 649 s of its 15 minutes, 370 s of them these (Verify run 52105643015).
verify_temporal_differential() {
  ./scripts/pnpm.sh run test:differential:hosted:built
}

# The oracle runs as its own gate so the Lean lane guard sees it here, after the restored `.lake`; `test:pipeline` is
# the same oracle behind a local build, and running both would run it twice.
verify_pipeline() {
  collect_failures
  ./scripts/pnpm.sh run test:kernel-behavior-oracle:built
  ./scripts/pnpm.sh run test:model-corpus:built
  git diff --check
}

case "${1:-all}" in
  all)
    verify_common
    verify_lean_library
    verify_lean_measured
    verify_runtime
    verify_cib_oracle
    verify_differential
    verify_differential_invariance
    verify_temporal
    verify_temporal_capacity
    verify_temporal_failing
    verify_temporal_silent
    verify_temporal_rebuild
    verify_temporal_differential
    verify_pipeline
    ;;
  lean-library) verify_lean_library ;;
  lean-checks) verify_lean_checks ;;
  lean-clean) verify_lean_clean ;;
  lean-increments) verify_lean_increments ;;
  runtime) verify_common; verify_runtime ;;
  cib-oracle) verify_cib_oracle ;;
  differential) build_verification_typescript; verify_differential ;;
  differential-invariance) build_verification_typescript; verify_differential_invariance ;;
  schedule-oracle) build_verification_typescript; verify_schedule_oracle ;;
  temporal) verify_temporal ;;
  temporal-capacity) verify_temporal_capacity ;;
  temporal-failing) verify_temporal_failing ;;
  temporal-silent) verify_temporal_silent ;;
  temporal-rebuild) verify_temporal_rebuild ;;
  temporal-differential) verify_temporal_differential ;;
  pipeline) verify_pipeline ;;
  *) echo "usage: $0 [all|lean-library|lean-checks|lean-clean|lean-increments|runtime|cib-oracle|differential|differential-invariance|schedule-oracle|temporal|temporal-capacity|temporal-failing|temporal-silent|temporal-rebuild|temporal-differential|pipeline]" >&2; exit 2 ;;
esac
exit "$verify_failed"
