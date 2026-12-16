#!/bin/sh

# Memory brake for the process tree of one wrapper: memory-brake.sh <wrapper-pid> <limit-kib> <marker>
# Preflight, which the wrappers run before they start a command:    memory-brake.sh --check
#
# `scripts/lake.sh` and `scripts/pnpm.sh` each start it on their own pid, so every local Lean and
# every local Node process tree runs under it. macOS has no hard process-tree memory ceiling and
# ignores `ulimit -v`, and a V8 heap cap misses Buffers, native memory and child processes. Two
# incidents set the rule:
# - 2026-10-14: a kernel-reduced conformance module reached a 13 GB footprint in a Lean build and
#   filled the host's swap (Finding 78 of the retired process assessment ledger).
# - 2026-11-13: a Node population test under an uncommitted host change drove a 16 GB host to 145 GB.
# This is an emergency brake, not a measurement; the resource bounds live in the wrappers' manifest
# values (`package.json` `config`) and in docs/kernel/ENGINEERING-POLICY.md#local-loop.
#
# It sums the physical footprint of the wrapper's descendants every two seconds and, above the limit,
# records the total in the marker and terminates them. macOS reads `phys_footprint`, which includes
# compressed pages; resident size alone reported 0.8 GB for that 13 GB process. Linux reads resident
# plus swapped pages. The loop ends with the wrapper, so it cannot outlive the command it guards.
#
# A brake that cannot read the process table terminates nothing, so it must say so rather than sum an
# empty table to zero. A readable table always lists the brake's own pid; an empty one, one without
# that pid and a failed reader are a failed read, never "no descendants". Two signals follow, both
# under exit status 69 of the wrappers, which already use it for a brake that cannot work here:
# - `--check` exits 69 when the table or the footprint of the process itself cannot be read, and the
#   wrappers refuse to start their command then, so no lane starts unmonitored;
# - a run whose measurements fail for `blind_limit` consecutive samples is recorded in
#   "$marker.blind", which the wrappers report after the command, since a brake that cannot measure
#   cannot be told to stop a tree. A sample fails when the table cannot be read, or when the footprint
#   of a process that was measured before is empty although the process is still there: it has not
#   exited and is no zombie, which `footprint` cannot read either. A process that never answered
#   denies the read, which no later sample changes, so it never fails a sample. A single failed sample
#   is not recorded: `ps` and `footprint` can fail transiently, often under the memory pressure the
#   brake exists for, and the next sample measures again.

set -u

brake_pid=$$
blind_limit=3

if [ "${1:-}" = --check ]; then
  check_only=true
else
  check_only=false
  wrapper_pid=$1
  limit_kib=$2
  marker=$3
fi

# Linux reads `/proc` because minimal images such as the measurement container ship no `ps`; an empty
# process table would sum to zero and silently disarm the brake (Finding 78).
process_table() {
  if [ -d /proc/self ]; then
    for stat in /proc/[0-9]*/stat; do
      read -r line 2>/dev/null < "$stat" || continue
      rest=${line##*) }
      # shellcheck disable=SC2086
      set -- $rest
      printf '%s %s\n' "${line%% *}" "$2"
    done
  else
    ps -A -o pid= -o ppid=
  fi
}

# The process table, or a failure and no output when it cannot be read. `ps` under a sandbox answers an
# empty table with status 0, so only the brake's own pid proves a read.
readable_table() {
  table=$(process_table 2>/dev/null) || return 1
  printf '%s\n' "$table" | awk -v brake="$brake_pid" '$1 == brake { found = 1 } END { exit !found }' || return 1
  printf '%s\n' "$table"
}

# The pids below the wrapper, or a failure when the table cannot be read.
descendants() {
  snapshot=$(readable_table) || return 1
  printf '%s\n' "$snapshot" | awk -v root="$wrapper_pid" -v brake="$brake_pid" '
    { children[$2] = children[$2] " " $1 }
    END {
      queue = root
      while (queue != "") {
        split(queue, current, " "); queue = ""
        for (index_ in current) {
          count = split(children[current[index_]], next_, " ")
          for (i = 1; i <= count; i++) {
            if (next_[i] == brake) continue
            print next_[i]; queue = queue " " next_[i]
          }
        }
      }
    }'
}

footprint_kib() {
  case $(uname -s) in
    Darwin)
      footprint -p "$1" 2>/dev/null | awk '
        $1 == "phys_footprint:" {
          scale = ($3 == "GB") ? 1048576 : ($3 == "MB") ? 1024 : ($3 == "KB") ? 1 : 1 / 1024
          printf "%d\n", $2 * scale; exit
        }'
      ;;
    *)
      awk '$1 == "VmRSS:" || $1 == "VmSwap:" { total += $2 } END { printf "%d\n", total }' \
        "/proc/$1/status" 2>/dev/null
      ;;
  esac
}

# The state letters of a process (`S`, `R`, `Z`, ...), nothing when it is gone or its state cannot be read.
process_state() {
  if [ -d /proc/self ]; then
    read -r line 2>/dev/null < "/proc/$1/stat" || return 0
    rest=${line##*) }
    printf '%s\n' "${rest%% *}"
  else
    ps -o stat= -p "$1" 2>/dev/null | tr -d ' '
  fi
}

# Whether `$1` is still there to measure, read after a failed footprint read so that a process which exited in
# between counts as gone. A zombie holds its pid until its parent reaps it but no memory.
still_there() {
  case $(process_state "$1") in
    '' | Z*) return 1 ;;
  esac
}

# The tree is walked once, before the first signal: a descendant whose parent dies is re-parented out of
# the wrapper's tree, so a later walk misses exactly the process that outlived TERM, and that orphan
# then keeps running and holds the wrapper's output open. The doomed set is gone before the brake
# exits, and the wrappers wait for the brake, so no braked process outlives its wrapper. Reusing a
# doomed pid within the two-second grace would take a wrap of the whole pid space. `$1` is the tree the sampling
# pass just measured: it stands in when the table cannot be read again, which a brake under memory pressure may
# find, and the walk after the grace tolerates a failed read too, since the doomed set is killed regardless.
terminate() {
  if ! doomed=$(descendants); then doomed=$1; fi
  for pid in $doomed; do kill -TERM "$pid" 2>/dev/null; done
  sleep 2
  late=$(descendants) || late=
  for pid in $doomed $late; do kill -KILL "$pid" 2>/dev/null; done
  for _ in 1 2 3 4 5 6 7 8 9 10; do
    alive=
    for pid in $doomed; do kill -0 "$pid" 2>/dev/null && alive=1; done
    [ -z "$alive" ] && return
    sleep 1
  done
}

if [ "$check_only" = true ]; then
  if ! readable_table >/dev/null; then
    echo "memory-brake: the process table cannot be read, so the brake could not see a process tree" >&2
    exit 69
  fi
  if [ -z "$(footprint_kib "$brake_pid")" ]; then
    echo "memory-brake: the footprint of a process cannot be read, so the brake could not measure a process tree" >&2
    exit 69
  fi
  exit 0
fi

peak_kib=0
blind_samples=0
longest_blind=0
measured=" "
while kill -0 "$wrapper_pid" 2>/dev/null; do
  total_kib=0
  failed=true
  if tree=$(descendants); then
    failed=false
    measured_now=" "
    for pid in $tree; do
      sample=$(footprint_kib "$pid")
      if [ -n "$sample" ]; then
        measured_now="$measured_now$pid "
        total_kib=$((total_kib + sample))
      else
        case $measured in
          *" $pid "*)
            # Measured in the last pass, so the read can be done: a failure unless the process went away since.
            if still_there "$pid"; then
              measured_now="$measured_now$pid "
              failed=true
            fi
            ;;
        esac
      fi
    done
    measured=$measured_now
  fi
  if [ "$failed" = true ]; then
    blind_samples=$((blind_samples + 1))
    if [ "$blind_samples" -ge "$blind_limit" ] && [ "$blind_samples" -gt "$longest_blind" ]; then
      longest_blind=$blind_samples
      printf '%s\n' "$longest_blind" > "$marker.blind"
    fi
  else
    blind_samples=0
  fi
  # The wrapper reads the largest sampled total from "$marker.peak" for an optional peak report.
  if [ "$total_kib" -gt "$peak_kib" ]; then
    peak_kib=$total_kib
    printf '%s\n' "$peak_kib" > "$marker.peak"
  fi
  if [ "$total_kib" -gt "$limit_kib" ]; then
    printf '%s\n' "$total_kib" > "$marker"
    terminate "$tree"
    exit 0
  fi
  sleep 2
done
