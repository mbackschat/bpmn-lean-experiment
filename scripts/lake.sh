#!/bin/sh

# The project's only entry point for Lean builds, tests, and executables.
#
# It exists to bound Lean's build parallelism, which is a memory bound rather than a speed
# preference. This repository decides finite fixtures in the kernel, and kernel reduction holds its
# terms in resident memory, so the peak multiplies across concurrently elaborated modules. Lake sizes
# its build thread pool from LEAN_NUM_THREADS, or from the logical processor count when unset, and
# exposes no --jobs option: measured on an 8-core host, an unpinned build ran four concurrent `lean`
# processes above 2 GB each and peaked at 7978 MB, against 2411 MB at one thread and 4699 MB at two.
# The pool is a target rather than a hard limit, because Lean may exceed it to avoid deadlock, so
# this bounds the peak without pretending to cap it.
#
# Wrapping every invocation is what makes the pin hold. Exporting it from the gates alone left the
# documented experiment commands, and any Lean build typed directly, running at the host's core
# count; `scripts/verification-entrypoint.test.ts` now rejects a bare `lake` in any instruction
# surface. `package.json`'s `config.leanBuildThreads` owns the value. The wrapper always replaces an
# inherited LEAN_NUM_THREADS value: an ambient or agent-supplied override must never turn an ordinary
# project command into an unbounded host build. The project lock, shared by every checkout of this
# repository and ignoring other projects, prevents two Lean process trees of this project from
# multiplying that bounded peak.
#
# `run <source.lean> [args...]` deliberately uses Lean's interpreter after the owning gate has built
# that source module. Runtime witnesses need their `main`; they do not need Lake to regenerate and
# compile the same transitive closure as native C merely to execute it.

set -eu

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
eval "$("$script_dir/pinned-toolchain.sh")"

# The development pin protects a contributor's machine. A GitHub-hosted Linux runner is a disposable
# host with 16 GB for public repositories (docs.github.com, "GitHub-hosted runners" reference), so it
# takes the manifest's CI pair; the brake still terminates its tree fail-closed above the CI limit.
# A self-hosted runner, or a local shell that merely sets GITHUB_ACTIONS, keeps the development pin.
github_hosted=false
if [ "${GITHUB_ACTIONS:-}" = true ] && [ "${RUNNER_ENVIRONMENT:-}" = github-hosted ] &&
  [ "$(uname -s)" = Linux ]; then
  github_hosted=true
  required_lean_build_threads=$required_lean_ci_build_threads
  required_lean_memory_brake_mib=$required_lean_ci_memory_brake_mib
fi

owner_full_build=false
if [ "${1:-}" = "--full-build" ]; then
  # Agents have no terminal, so the option hidden in a script of theirs stays refused.
  if [ ! -t 0 ] || [ -n "${CLAUDECODE:-}" ]; then
    echo "LEAN_BUILD_REFUSED --full-build is the owner's, in a terminal of their own" >&2
    exit 64
  fi
  owner_full_build=true
  shift
fi

if [ "${1:-}" = "run" ]; then
  shift
  if [ "$#" -eq 0 ]; then
    echo "LEAN_BUILD_REFUSED run requires one Lean source path" >&2
    exit 64
  fi
  set -- env lean --run "$@"
fi

# No full Lean build runs on a development computer (owner, 2026-12-26: it must stay usable at any time): GitHub's
# hosted runners build the library, and only the owner lifts the refusal, with `--full-build` as the first argument.
# Classification fails closed: only up to three named modules of `Kernel` are targeted; the whole library, an
# executable, Lake's tests, every package, facet or default-target spelling, and every option but verbosity and
# `--no-build` count as full. A name says nothing about the work, so `refuse_stale_imports` measures it below. A permitted
# invocation prints nothing, because retained Lean memory receipts hash the build output.
targeted_modules=3
full_build=false
measure_build=false
case "${1:-}" in
  test | exe) full_build=true ;;
  env) case "${2:-}" in lake | */lake | */lake.sh) full_build=true ;; esac ;;
  build)
    modules=0
    for target in "$@"; do
      case "$target" in
        build | -q | -v | --quiet | --verbose | --no-build) ;;
        Kernel.?* | +Kernel.?*) modules=$((modules + 1)) ;;
        *) full_build=true ;;
      esac
    done
    if [ "$modules" -eq 0 ] || [ "$modules" -gt "$targeted_modules" ]; then full_build=true; fi
    if [ "$github_hosted" = false ] && [ "$owner_full_build" = false ]; then measure_build=true; fi
    ;;
esac
if [ "$full_build" = true ] && [ "$github_hosted" = false ] && [ "$owner_full_build" = false ]; then
  echo "LEAN_BUILD_REFUSED a full Lean build runs only in GitHub CI; build at most $targeted_modules named Kernel.* modules here. Only the owner may add --full-build" >&2
  exit 64
fi

lean_memory_brake_mib=$required_lean_memory_brake_mib
if [ "${LEAN_MEMORY_BRAKE_MIB+set}" = set ]; then
  case "$LEAN_MEMORY_BRAKE_MIB" in
    '' | *[!0-9]* | 0*)
      echo "LEAN_BUILD_REFUSED LEAN_MEMORY_BRAKE_MIB must be a positive whole number of MiB" >&2
      exit 64
      ;;
  esac
  if [ "$LEAN_MEMORY_BRAKE_MIB" -lt "$required_lean_memory_brake_mib" ]; then
    lean_memory_brake_mib=$LEAN_MEMORY_BRAKE_MIB
  fi
fi
if [ "$(uname -s)" = Darwin ] && ! command -v footprint >/dev/null 2>&1; then
  echo "LEAN_BUILD_REFUSED the memory brake needs macOS footprint(1)" >&2
  exit 69
fi
if [ "$(uname -s)" != Darwin ] && [ ! -r /proc/self/stat ]; then
  echo "LEAN_BUILD_REFUSED the memory brake needs a readable /proc" >&2
  exit 69
fi
# A brake that cannot read the process table or a footprint sums every tree to zero, so no Lean process
# starts under one (see scripts/memory-brake.sh).
if ! "$script_dir/memory-brake.sh" --check; then
  echo "LEAN_BUILD_REFUSED the memory brake cannot measure a process tree here, so no Lean process would run under it" >&2
  exit 69
fi

lean_build_lock="/tmp/bpmn-lean-experiment-$(id -u).lake-build.lock"
if ! mkdir "$lean_build_lock" 2>/dev/null; then
  echo "LEAN_BUILD_REFUSED another Lean build is active, or the fail-closed lock remains at $lean_build_lock" >&2
  exit 75
fi

lean_memory_brake_marker="/tmp/bpmn-lean-experiment-$(id -u).memory-brake.$$"
lean_memory_brake_pid=

cleanup_lean_build_lock() {
  if [ -n "$lean_memory_brake_pid" ]; then
    kill "$lean_memory_brake_pid" 2>/dev/null || true
  fi
  rm -f "$lean_memory_brake_marker" "$lean_memory_brake_marker.peak" "$lean_memory_brake_marker.blind"
  rmdir "$lean_build_lock" 2>/dev/null || true
}
trap cleanup_lean_build_lock 0
trap 'exit 130' 1 2 15

LEAN_NUM_THREADS="$required_lean_build_threads"
export LEAN_NUM_THREADS

# Every Lean process tree runs under the memory brake; see scripts/memory-brake.sh.
"$script_dir/memory-brake.sh" "$$" "$((lean_memory_brake_mib * 1024))" "$lean_memory_brake_marker" &
lean_memory_brake_pid=$!

# Lake compiles every stale module below a named one: on 2026-12-27 builds of one to three named modules compiled up to
# 191 of about 450. So all that the named modules import must be current, which Lake answers without building; then only
# the named modules compile. An unreadable source or a failed answer refuses too.
refuse_stale_imports() {
  named=" "
  sources=
  for target in "$@"; do
    case "$target" in build | -*) continue ;; esac
    module=${target#+}
    module=${module%%:*}
    source_file="$(printf '%s' "$module" | tr . /).lean"
    if [ ! -r "$source_file" ]; then
      echo "LEAN_BUILD_REFUSED cannot read $source_file, so what $module would build is unknown; run from the checkout's root, or push the branch and let GitHub CI build it" >&2
      exit 64
    fi
    named="$named$module "
    sources="$sources $source_file"
  done
  set --
  # Module names and their paths hold no space, so both lists split safely.
  for module in $(sed -nE 's/^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+(all[[:space:]]+)?(Kernel[A-Za-z0-9_.]*).*$/\4/p' $sources | sort -u); do
    case "$named" in *" $module "*) ;; *) set -- "$@" "$module" ;; esac
  done
  if [ "$#" -eq 0 ]; then return; fi
  if lake build --no-build "$@" >/dev/null 2>&1; then import_status=0; else import_status=$?; fi
  # 3 is Lake's `noBuildCode` (Lake/Build/Run.lean).
  case "$import_status" in
    0) return ;;
    3) why="modules below${named}are not current, so more than the named modules would compile" ;;
    *) why="Lake could not say (exit $import_status) whether the modules below${named}are current" ;;
  esac
  echo "LEAN_BUILD_REFUSED $why; push the branch and let GitHub CI build it. Only the owner may add --full-build" >&2
  exit 64
}
if [ "$measure_build" = true ]; then refuse_stale_imports "$@"; fi

if lake "$@"; then
  lake_status=0
else
  lake_status=$?
fi
# The peak goes to a caller-named file, never to output, because retained memory receipts hash the
# build output; the larger value wins so that one job's several invocations report their maximum.
if [ -n "${LEAN_MEMORY_PEAK_FILE:-}" ] && [ -s "$lean_memory_brake_marker.peak" ]; then
  run_peak_kib=$(cat "$lean_memory_brake_marker.peak")
  previous_peak_kib=$(cat "$LEAN_MEMORY_PEAK_FILE" 2>/dev/null) || previous_peak_kib=0
  case $previous_peak_kib in '' | *[!0-9]*) previous_peak_kib=0 ;; esac
  if [ "$run_peak_kib" -gt "$previous_peak_kib" ]; then
    printf '%s\n' "$run_peak_kib" > "$LEAN_MEMORY_PEAK_FILE"
  fi
fi
if [ -s "$lean_memory_brake_marker" ]; then
  # The brake ends the whole tree before it exits; returning earlier would leave an orphan running.
  wait "$lean_memory_brake_pid" 2>/dev/null || true
  echo "LEAN_MEMORY_BRAKE terminated the Lean process tree at $(($(cat "$lean_memory_brake_marker") / 1024)) MiB, above the ${lean_memory_brake_mib} MiB brake; record the breach and diagnose its mechanism before rebuilding" >&2
  exit 70
fi
if [ -s "$lean_memory_brake_marker.blind" ]; then
  echo "LEAN_MEMORY_BRAKE_BLIND the brake could not measure the process tree for $(cat "$lean_memory_brake_marker.blind") consecutive samples, so the Lean process tree ran unmonitored and its result is not certified within the ${lean_memory_brake_mib} MiB brake" >&2
  exit 69
fi
exit "$lake_status"
