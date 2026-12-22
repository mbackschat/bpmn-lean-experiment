#!/bin/sh
# Join the F1 spike into one module file in $1 (a scratch directory) with its fixtures, for
# `nice -n 10 timeout 1200 ./scripts/lake.sh env lean "$1/Joined.lean"` from the repository root.
# Scope: writes only $1/Joined.lean and $1/fixtures/; reads spikes/k5b-f1/.
set -eu
out="$1"
here="$(dirname "$0")"
mkdir -p "$out/fixtures"
cp "$here/fixtures/pair.json" "$here/fixtures/changed.json" "$here/fixtures/espNoHold.json" "$out/fixtures/"
{
  echo 'module'
  # Every executable kernel module with its private part, so `native_decide` finds the code the witnesses run.
  find Kernel -name '*.lean' -not -path 'Kernel/Laws/*' -not -path 'Kernel/Proofs/*' | sed -e 's/[.]lean$//' -e 's#/#.#g' | sort |
    sed -e 's/^/import all /'
  echo 'import all Kernel.Proofs.Concurrency.EqualLocal'
  sed -e '/^module$/d' "$here/Offer.lean"
  cat "$here/Square.lean"
} > "$out/Joined.lean"
