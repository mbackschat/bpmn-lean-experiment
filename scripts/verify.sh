#!/bin/sh

set -eu

project_root=$(git rev-parse --show-toplevel)
cd "$project_root"

representative_bpmn_path="scenarios/user-task-discovery-completion/process.bpmn"
timer_start_bpmn_path="packages/bpmn-source/test/fixtures/timer-start-event.bpmn"
configured_task_bpmn_path="packages/bpmn-source/test/fixtures/configured-task.bpmn"
activity_boundary_message_bpmn_path="scenarios/activity-boundary-message/process.bpmn"

verify_common() {
  ./scripts/doctor.sh verify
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
  ./scripts/lake.sh build Kernel kernelRun
  # Guards 1 and 2 of the kernel rewrite proposal read the built kernel's environment.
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
  # owns the library build, so guard 15's clean-build measurement in `verify_lean_checks` never includes it.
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

verify_lean_budget() {
  # Guard 15 builds a fresh clone of HEAD, so it never touches this checkout. A reference build timed first on the same
  # runner turns its timings into seconds on the reference runner.
  KERNEL_BUILD_REFERENCE_CPU=$(node scripts/kernel-build-budget.ts calibrate)
  export KERNEL_BUILD_REFERENCE_CPU
  node scripts/kernel-build-budget.ts lean
}

# Guard 22's growth probe has a job of its own: beside guard 15's builds it held the Lean checks job within 90 s of its
# 10 minutes on the slowest runner (2026-11-30), where the job's limit would fail before the guards' bounds. It builds a
# fresh clone, so it needs no library output, and it calibrates on its own runner.
verify_lean_growth() {
  KERNEL_BUILD_REFERENCE_CPU=$(node scripts/kernel-build-budget.ts calibrate)
  export KERNEL_BUILD_REFERENCE_CPU
  node scripts/kernel-build-budget.ts growth
}

# Guard 15 bounds the mean of the two lanes' calibrated clean builds, as hosted `verify_lean_bound` does; each lane run
# alone bounds its own reading.
verify_lean_measured() {
  KERNEL_BUILD_CLEAN_RECORD=$(mktemp)
  export KERNEL_BUILD_CLEAN_RECORD
  verify_lean_checks
  verify_lean_budget
  verify_lean_growth
  node scripts/kernel-build-budget.ts bound $(cat "$KERNEL_BUILD_CLEAN_RECORD")
  rm -f "$KERNEL_BUILD_CLEAN_RECORD"
  unset KERNEL_BUILD_CLEAN_RECORD
}

# The one TypeScript build of the runtime and differential lanes; `all` builds once, in the runtime lane.
build_verification_typescript() {
  ./scripts/pnpm.sh run build:verification-typescript
}

verify_runtime() {
  build_verification_typescript
  ./scripts/pnpm.sh run test:kernel
  ./scripts/pnpm.sh run test:temporal-host
  # Guard 15's TypeScript bounds need node_modules, which only this lane installs. Its timings are read on the reference
  # runner, as the Lean lanes' are: a raw reading failed on a runner twice as slow over unchanged tests (Verify run
  # 48339039922).
  KERNEL_BUILD_REFERENCE_CPU=$(node scripts/kernel-build-budget.ts calibrate)
  export KERNEL_BUILD_REFERENCE_CPU
  node scripts/kernel-build-budget.ts typescript
  ./scripts/pnpm.sh run test:bpmn-source:built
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
  ./scripts/pnpm.sh run test:differential:hosted:built || temporal_status=1
  ./scripts/pnpm.sh run test:engine-api:hosted:built || temporal_status=1
  return "$temporal_status"
}

# The oracle runs as its own gate so the Lean lane guard sees it here, after the restored `.lake`; `test:pipeline` is
# the same oracle behind a local build, and running both would run it twice.
verify_pipeline() {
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
    verify_differential
    verify_differential_invariance
    verify_temporal
    verify_pipeline
    ;;
  lean-library) verify_lean_library ;;
  lean-checks) verify_lean_checks ;;
  lean-budget) verify_lean_budget ;;
  lean-growth) verify_lean_growth ;;
  runtime) verify_common; verify_runtime ;;
  differential) build_verification_typescript; verify_differential ;;
  differential-invariance) build_verification_typescript; verify_differential_invariance ;;
  schedule-oracle) build_verification_typescript; verify_schedule_oracle ;;
  temporal) verify_temporal ;;
  pipeline) verify_pipeline ;;
  *) echo "usage: $0 [all|lean-library|lean-checks|lean-budget|lean-growth|runtime|differential|differential-invariance|schedule-oracle|temporal|pipeline]" >&2; exit 2 ;;
esac
