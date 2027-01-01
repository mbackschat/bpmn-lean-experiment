#!/usr/bin/env bash
# Several sources of the fresh set at once, each in a process of its own: seated/side-by-side.sh <seconds> <source>...
set -uo pipefail
seconds=$1; shift
declare -a pids=()
for source in "$@"; do
  node --max-old-space-size=3000 seated/gate.mjs "$source" "$seconds" > "$RUNNER_TEMP/$source.log" 2>&1 &
  pids+=("$!")
done
status=0
index=0
for source in "$@"; do
  wait "${pids[$index]}" || { status=1; echo "READING FAILED: $source ended with an error"; tail -n 20 "$RUNNER_TEMP/$source.log" | sed 's/^/READING   /'; }
  index=$((index + 1))
done
for source in "$@"; do cut -c1-900 "$RUNNER_TEMP/$source.log"; done
exit "$status"
