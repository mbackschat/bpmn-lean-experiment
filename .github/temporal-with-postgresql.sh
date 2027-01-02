#!/usr/bin/env bash
# Starts the pinned Temporal server with a real PostgreSQL behind it, both on the machine's own loopback, and writes STORE=postgresql for the
# later steps. Where that server does not answer, the development server of compose.yaml takes its place, with its store in memory, and a
# READING line says so. The commands follow Temporal's own sample (temporalio/samples-server, compose/, MIT), read on 2027-01-01.
set -euo pipefail

postgresql=postgres:18.7-bookworm@sha256:d010eedf02d9fddccef1645e12d6ea4154b2b412606e130bc2149740613fcbc0
server=temporalio/server:1.31.2@sha256:b5ecdb8282bededae2a10c36e8d862e27d0bc2d247fc73c5416025997ab4a1da
tools=temporalio/admin-tools:1.31.2@sha256:dbc5fcd6ee8f0f4d808bf765af9a87dea9d8a283abfdcfbd2fc148496ba66107
development=temporalio/temporal:1.8.1@sha256:59561b9ef060eaeb1f46cb6a1842d6cbdd8a393eb3b6d315ecef5fe2f0b1d7a6

# Whether the command succeeds within so many seconds.
within() {
  local seconds=$1 until=$((SECONDS + $1)); shift
  until "$@" > /dev/null 2>&1; do
    if ((SECONDS >= until)); then echo "not within $seconds s: $*"; return 1; fi
    sleep 1
  done
}
frontend() { docker run --rm --network host "$tools" temporal operator cluster health --address 127.0.0.1:7233; }
schema() {
  docker run --rm --network host --env SQL_PASSWORD=temporal "$tools" sh -euc '
    tool() { temporal-sql-tool --plugin postgres12 --ep 127.0.0.1 -p 5432 -u temporal "$@"; }
    for each in "temporal temporal" "temporal_visibility visibility"; do
      set -- $each
      tool --db "$1" create
      tool --db "$1" setup-schema -v 0.0
      tool --db "$1" update-schema -d "/etc/temporal/schema/postgresql/v12/$2/versioned"
    done'
}

durable() {
  docker run --detach --name postgresql --network host --env POSTGRES_USER=temporal --env POSTGRES_PASSWORD=temporal "$postgresql" || return 1
  # The image starts a first server without a port to set itself up, so only an answer over TCP is the real one.
  within 60 docker exec postgresql pg_isready --host 127.0.0.1 --username temporal || return 1
  schema || return 1
  local settings; settings=$(mktemp -d)
  # Every setting stays the server's own but this one of the sample, which has a fresh database's search attributes read at once. The file must exist.
  printf 'system.forceSearchAttributesCacheRefreshOnRead:\n  - value: true\n' > "$settings/settings.yaml"
  chmod -R a+rX "$settings"
  # Four history shards are the sample's number for a try; 128 is a small installation's.
  docker run --detach --name temporal --network host --volume "$settings:/etc/temporal/measure:ro" \
    --env DB=postgres12 --env DB_PORT=5432 --env POSTGRES_SEEDS=127.0.0.1 --env POSTGRES_USER=temporal --env POSTGRES_PWD=temporal \
    --env NUM_HISTORY_SHARDS=128 --env BIND_ON_IP=127.0.0.1 --env LOG_LEVEL="${SERVER_LOG:-warn}" --env PROMETHEUS_ENDPOINT=127.0.0.1:9476 \
    --env DYNAMIC_CONFIG_FILE_PATH=/etc/temporal/measure/settings.yaml "$server" || return 1
  within 90 frontend || return 1
}

docker pull --quiet "$tools"
if durable; then
  echo "STORE=postgresql" >> "$GITHUB_ENV"
  echo "READING the store is PostgreSQL 18.7, the server Temporal 1.31.2 with 128 history shards"
else
  docker logs --tail 40 temporal || true
  docker logs --tail 20 postgresql || true
  docker rm --force temporal postgresql || true
  docker run --detach --name temporal --network host "$development" server start-dev --ip 127.0.0.1 --headless --metrics-port 9476
  within 90 frontend
  echo "STORE=memory" >> "$GITHUB_ENV"
  echo "READING the store is IN MEMORY, since the server with PostgreSQL did not answer: no number below tells of a real database"
fi
