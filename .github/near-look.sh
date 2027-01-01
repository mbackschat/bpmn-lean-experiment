#!/bin/bash
# One measurement with servers of its own. usage: near-look.sh <open> <closed at most> <seconds for the measurement>
set -uo pipefail
label="READING $1 open, at most $2 closed:"
# The fill of the closed entries takes long enough without a log of each index that it builds.
settings=(); test "$2" -eq 0 || settings=(-c wal_level=minimal -c max_wal_senders=0)
timeout 300 bash .github/servers.sh ${settings[@]+"${settings[@]}"} || { echo "$label THE SERVERS DID NOT START"; exit 1; }
echo "$label disk before $(df -h / | tail -1)"
timeout --kill-after=20 "$3" node .github/near-look.mjs "$1" "$2" "$3"
status=$?
echo "$label exit $status (124: cut off after $3 s), disk after $(df -h / | tail -1)"
test "$status" -eq 0 || docker logs --tail 40 temporal 2>&1 | cut -c1-600
exit "$status"
