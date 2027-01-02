#!/usr/bin/env bash
# Starts PostgreSQL for this trial: the image that the product ships, its log in memory, and the stand-in that says how long a flush takes (flush.c).
# Writes its address to the file that is named, which no byte reaches through a program of its own (docker-proxy took 0.38 of a processor).
set -euo pipefail
image='postgres:18.7-bookworm@sha256:d010eedf02d9fddccef1645e12d6ea4154b2b412606e130bc2149740613fcbc0'
library="$RUNNER_TEMP/trial"
mkdir -p "$library" /dev/shm/log /dev/shm/pace
chmod 755 "$library" /dev/shm/pace
chmod 777 /dev/shm/log
gcc -shared -fPIC -O2 -D_GNU_SOURCE -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0 -o "$library/flush.so" .github/flush.c
echo 450 > /dev/shm/pace/flush
docker run --detach --name trial --env POSTGRES_PASSWORD=postgres --env POSTGRES_INITDB_WALDIR=/log/wal --env LD_PRELOAD=/trial/flush.so \
  --volume "$library:/trial:ro" --volume /dev/shm/log:/log --volume /dev/shm/pace:/pace:ro "$image" \
  -c shared_preload_libraries=pg_stat_statements -c pg_stat_statements.track_planning=on -c track_activity_query_size=16384 -c max_connections=150
address="$(docker inspect --format '{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}' trial)"
# The server of the preparation listens on no address, so the one that answers here is the real one.
for _ in $(seq 1 90); do docker exec trial pg_isready -U postgres -h "$address" > /dev/null && break; sleep 1; done
docker exec trial psql -U postgres -v ON_ERROR_STOP=1 -c "CREATE EXTENSION pg_stat_statements" -c "SELECT version()" -c "SHOW wal_sync_method" -c "SHOW fsync" -c "SHOW synchronous_commit"
docker exec --user postgres trial sh -c 'readlink -f "$PGDATA/pg_wal"; grep -c flush.so /proc/1/maps' || echo 'whether the stand-in is loaded is not known here; the trial measures it'
printf 'postgresql://postgres:postgres@%s:5432/postgres' "$address" > "$1"
