#!/usr/bin/env bash
# From the repository root with packages/kernel built, for one kind of generated program: is every run of every accepted program
# race-free (first block), and is every refused program whose orders disagree reported (second block)? No program is an error.
set -u
export IDX=1
kind="$1"
echo "== accepted $kind"
ORDERS=6 CAP=400 timeout 1000 node probe/routes/batch.mjs "$kind" 900 || exit 1
echo "== refused too $kind"
FORCE=1 ORDERS=30 CAP=400 timeout 1000 node probe/routes/batch.mjs "$kind" 900 1000000 || exit 1
