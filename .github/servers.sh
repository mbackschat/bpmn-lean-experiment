#!/bin/bash
# PostgreSQL 18.4 and Temporal Server 1.31.2, the version in the Temporal CLI that the repository pins, with its own schema, and the search attributes of the trial.
# PostgreSQL keeps its default settings but for two instruments and the time of each commit, which tells when a step was listed; the arguments add others.
# Of the server only the limit of list requests a second is lifted, as the cost of one is asked for.
set -euo pipefail
admin=temporalio/admin-tools:1.31.2@sha256:dbc5fcd6ee8f0f4d808bf765af9a87dea9d8a283abfdcfbd2fc148496ba66107
docker rm --force --volumes postgresql temporal > /dev/null 2>&1 || true
docker run --detach --name postgresql --network host --shm-size 1g --env POSTGRES_PASSWORD=postgres \
  postgres:18.4-bookworm@sha256:882236b897e39051d2368c5ccc6cda944904723506b2dfc97f2a8f5bc9afa382 \
  -c shared_preload_libraries=auto_explain,pg_stat_statements -c track_commit_timestamp=on "$@"
# Its first start listens on no address, so an answer there is the one that stays.
for _ in {1..60}; do docker exec postgresql pg_isready --quiet --host 127.0.0.1 && break; sleep 1; done
docker run --rm --network host --env SQL_PASSWORD=postgres "$admin" sh -euc '
  for database in temporal visibility; do
    name=temporal; test "$database" = temporal || name=temporal_visibility
    tool="temporal-sql-tool --plugin postgres12 --ep 127.0.0.1 -u postgres -p 5432 --db $name"
    $tool create
    $tool setup-schema -v 0.0
    $tool update-schema -d "/etc/temporal/schema/postgresql/v12/$database/versioned"
  done' > /dev/null
limits=$(mktemp -d)
printf 'frontend.namespaceRPS.visibility:\n  - value: 100000\n    constraints: {}\n' > "$limits/limits.yaml"
chmod -R a+rX "$limits"
docker run --detach --name temporal --network host --volume "$limits:/limits:ro" --env DYNAMIC_CONFIG_FILE_PATH=/limits/limits.yaml \
  --env DB=postgres12 --env DB_PORT=5432 --env POSTGRES_USER=postgres --env POSTGRES_PWD=postgres --env POSTGRES_SEEDS=127.0.0.1 --env BIND_ON_IP=127.0.0.1 \
  temporalio/server:1.31.2@sha256:b5ecdb8282bededae2a10c36e8d862e27d0bc2d247fc73c5416025997ab4a1da
docker run --rm --network host "$admin" sh -uc '
  try() { for _ in $(seq 60); do "$@" && return 0; sleep 2; done; return 1; }
  try temporal operator namespace create --address 127.0.0.1:7233 --namespace default --retention 72h &&
  try temporal operator search-attribute create --address 127.0.0.1:7233 --namespace default \
    --name StepTime --type Datetime --name StepMs --type Int --name StepText --type Keyword --name StepSlot --type Int &&
  temporal operator search-attribute list --address 127.0.0.1:7233 --namespace default | grep Step' && exit 0
docker logs --tail 60 temporal
exit 1
