import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { randomUUID } from "node:crypto";
import { tmpdir } from "node:os";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  createPostgresqlRuntime,
  platformSchemaEpoch,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const executablePath = fileURLToPath(new URL("../../dist/main.js", import.meta.url));
const expectedMigrationNames = [
  "0001_artifact-store__2c11c29d4b0093575693e0c4986d40eca958e3b42a0860484fe2be82abbd0a28",
  "0002_definitions__42024e51f714ff4b391589bd0457a407ec1549848fe108b08d4d37bf13805302",
  "0003_operate__6ca859cfc09c957bfa8a864724f53ca5cb95fa5eccdad2d3fbbb58fb2cee02ed",
  "0004_work__72d8506b3ff9553dba17e54679cc4793432863d1052eb8f4fc213b78e8abee61",
  "0005_audit__df6b5d0e263678efefd23f2c92215d79d08634ac7fe0188386ff11e43f3878de",
  "0006_recovery-leases__f09ab3db8bea84936c0695601288a26b01ba2268b6db00df82c8f9ca8baeceb9",
  "0007_work-snapshot-projections__7ce3355fe4f46448e40657fe33eec4571eb4ebe881f1bec52b23cd3a699c8238",
  "0008_incident-snapshot-projections__a3c73e69925839b8194d987d96786190ee9829fb981c9c66bb7ded72999a6e43",
  "0009_projection-freshness__4be40408ea54a7eff181520e52acfa0d4685b76ce141d5b6f9b39b844e849ea9",
  "0010_definitions-process-locator__ee9f0d01f34e89b0fcc0e28a38eb1446badb9d025e6d780f2e2f1971131db611",
  "0011_definitions-start-command__681798219edab00a928b6289190b823aff6836027d40012d55707cb1ef332b8d",
  "0012_failed-process-publication__b0668bf6f541e5dd02f76021c9ffa63861e937ed430cb216e5f9fb7865c35a9a",
  "0013_definitions-source-overlay__ff4e6100a8c2623babacdad43ca474a49e29598b1ef37687ea2d6b23239d943b",
  "0014_definitions-engine-registration__06aabace6867ec7acab06c22aefb07cb6416bf1119c9a09d63839e6600611fa5",
  "0015_definitions-schedule-occurrence__d29893488bac6eb463ae1dad0d29b80d69e01409019f8214976f7e60b100273b",
  "0016_terminated-process-publication__aff34b56f82bd203ab40716c889585726d8cb32300e55e6af399fcc865860800",
  "0017_work-completion-submission-start__2d919ccf0f78688163adb1b55f7474916aaeb8f0ba9553c0be97095b212e7f8b",
  "0018_work-snapshot-unsupported-tasks__6f0ecd1ad7de39bbb28aa071b5f4f46f228b807053552a6e9f8fa60655be414b",
  "0019_incident-snapshot-unsupported-incidents__cb6ed7703cac9115dff9ba27107f051e4b03a97fe41ad7174e2aa692328142ac",
  "0020_audit-incident-generations__7cfe4f4132f3962fcc5575f4c06fc25c7e696363af263998eaab06611b4c67c4",
  "0021_stopped-process-publication__ef0e88cd692a184b3d134325d9286e65a159a2cee9a482baf2bbfc6f56115bcf",
  "0022_snapshot-failures-read-again__9ce49120c036989a89196b4bd4a38609ae8723baf60fac4942723d8e1140e267",
  "0023_incident-outcome-and-ended-instances__4bfc58ada6098b04884c8b2d012f8d65d792629ab7dbae53a02a23eaa86de851",
  "0024_incident-snapshot-unread-items__26608ba86838966a8e7bd6b0138bdc8df83de6810abefa93c206737a8a16ffa1",
  "0025_work-snapshot-unread-items__9c7827b91bb935a27e208a3bdc95fc43c4c34516f52640ec7476017e8c794def",
  "0026_snapshot-failures-told-as-unread__a8eb6f015e92e62149a071cf4d83b0764bc3b2a128496d4c7bb14f58d57da97d",
  "0027_work-completion-field-names__5ccfe81c1fc6045ccf2177072371ebec21739a1b3494e2b968b3edee3392bf1e",
  "0028_held-steps__dff90b7fefafaeec703104ba186a10c637ba3de31aff0fa9ec5b33af0d4f5e38",
  "0029_cancel-instance__221d478e6f674bd985bbcf0e025777c0d1aaae1ecbbfc91621bd7ed2dc81bc71",
  "0030_untaken-steps__dfd65b7817f1878a0010f4509ea85986a8e4d2d29790e6984b06127e65c03774",
  "0031_snapshot-closed-count__7e3abe00de91ba0d606c3cf7af4c47b2f4aece430a947e6abdefc5d51f968fed",
  "0032_step-statistics__c1ab5c984f02f6eba1c0cdf519a7c6dcb8ae775050d67fd39c6759acf293fc0b",
  "0033_registration-time__c64223c825f79e46e2630a0336ec20e6912710485478aa5f9437f5063a47b50b",
  "0034_history-gaps__3213b5239708ffc7354c0a8b7f842a639a19363008d3a9b3c4e28940818009c8",
  "0035_engine-population__0b899b9c3fd1cc0d526c95435eb1963a4129b13dae3bcf96fbc9856335128b73",
  "0036_instance-search__0e450b14a8b496796fc8c2775c2c62a9495ef208256168d61b8f7cf511b7bedb",
  "0037_definitions-address-taken__e01ee50c419d1ff2a76caecac741d8098a549ce2975dcdf8a26ac1865da76bce",
  "0038_taken-up-instances__cfc2d5022926b4754e2ec30eb371787baa1cca1393fe1014cc0ff7b2cdc7bc7b",
  "0039_definitions-decision-files__98800b838b5c3adac4647917b63b4261eba0a91201532017d29db85fab719803",
  "0040_engine-started-instances__aa8560f9ad7d422815c490428882f8447536bf4d62930f1e3bcbd910865dee06",
  "0041_released-instances__ce8bf25c81c8f1ddfd3c435464204b0b284166301c60e23762236a4ebc60459b",
  "0042_definitions-timer-starts__0c20ec08e6fe76e0d4d7f8de657171e0ce7d473f84e5a37dc3c7c2cbea1e273b",
  "0043_lists-of-open-items__6fc13cb8167fdfaee10001aedcf280c8327aef6d0af8077fc978a32bd6d07399",
  "0044_definitions-confirmed-message-starts__ae25603c0acf106d9a94f1b5351008ca10e7065ef50dc6ca4911c46c3e140c6e",
  "0045_reading-wishes__8d2691952f98ff187173a058a393a11ccc71ba6e33dfcaed14319f28c890be81",
  "0046_open-steps-and-step-keys__8a8081573373a782c0051628aec7aed3da8d7abcb0a4a1e52087a5ae6fb2ffb4",
  "0047_later-actions-and-settled-losses__4b678d4ca7f3351c329d10ce7acd1b98577db0fcb86847537914f428fd3a8ce2",
  "0048_business-keys__ea3a8ff07b26da6f29772e912a8ffadd0776fac2116e19c068a4e4062e6ce6e4",
  "0049_time-of-a-stop__9d1947df1e2d21ee61bd15a91526db4667c2286f971be06e335025bca5b24cf4",
  "0050_business-key-search-and-message-starts__b48fd66c3674205a8ebe3d7c85bcccc3594435cf5b678b47b4c0d9a480bc9aa2",
  "0051_definitions-processes__cbffc4f4afdb95075c864cfb95d93ba92bc9683b18c101ccada3fcee1d61a11e",
  "0052_instance-readings__4e60e88c5b698c71894977af553a288304daf3bd7d78ddd995613e71202a3ea7",
  "0053_waiting-steps__6958985206913087f826d44b60be57e56fad06fbacf682e12b931bf8c5d9787b",
  "0054_action-history-checks__4e40062b13c7411889c1af52a634c26d9b3d0e185c92dae910a42e1f4c1e9582",
  "0055_free-cancelled-dates__348db713257dcd08ec39e67cb3862232eb820029c38c9803af1e217a67e30f63",
  "0056_due-readings__893730c7483771860339be15ce7638c79e10b737ebecc6c0b97fe3e4b1510816",
  "0057_message-starts-without-an-operation__553c7144dfdbd08b2c46bac3348e1581da49f3f90c4c3bf3f4ea15fbd97ff2bc",
  "0058_who-started-an-instance__7f7ce258bbaaf6c9989778e1319a8cfa0646ab8ce5e034c1f432c2aeaccd7fc9",
  "0059_tasks-without-a-group__d5f60c20b30bb0808f5d6c18bd4eec6a09eb68a714f40d83309acca5e32bb989",
  "0060_known-history-damage__07897838db4524472467fa982eedeae47a13f9abfda191beeceb6bb99930dade",
  "0061_sent-messages__f200ca7872b8bb752acc57dc5cc3dda1d028d877de22b5aa43b43ba5aae14c7e",
  "0062_starts-that-hold-their-starter__73db552db0ee00930fb26b36b1d218df8b0dd585340c9589b84042b87070b30b",
  "0063_history-days-of-versions__bc282a5fa3873ce72c52bb637701ea5e872043b1300631f56e7faf7ada972d88",
  "0064_ends-and-deletion-setting__a77cfdae55839d62b24b4174821c80d94804f8b15b785a3689c2bb4d18732c91",
  "0065_deleted-instances__fe41616d2d4cc6064baf3313863de7277989ed6c65eeb3d58fa6e8daac5489a8",
  "0066_tried-leases__39c124396937488e1099f4ab878a3f7ee88a11dc6bf75e2272f17b303adf36b9",
  "0067_pages-of-open-tasks__6729526ca9a476ca32ac7924ce3fdeb34b03e28a02e5922c9e8dcbfbe88f9ec7",
  "0068_near-look-at-ends__e946447cef0948bb4b3e00c6d7da6999bbc769794baf6efb0539566789d23f62",
] as const;
const requiredRelations = [
  "bpmn_platform.exact_artifacts",
  "bpmn_platform.definition_versions",
  "bpmn_platform.operate_process_instances",
  "bpmn_platform.operate_incident_snapshot_control",
  "bpmn_platform.work_processes",
  "bpmn_platform.work_snapshot_control",
  "bpmn_platform.audit_work_events",
  "bpmn_platform.audit_incident_events",
  "bpmn_platform.recovery_leases",
] as const;

function runtime(connectionString: string, applicationName: string): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName,
    maxConnections: 2,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000,
    lockTimeoutMs: 5_000,
    idleInTransactionSessionTimeoutMs: 5_000,
  });
}

async function runMigrationApplication(connectionString: string): Promise<{
  readonly stdout: string;
  readonly stderr: string;
}> {
  return await new Promise((resolve, reject) => {
    execFile(
      process.execPath,
      [executablePath],
      {
        cwd: tmpdir(),
        encoding: "utf8",
        env: {
          ...process.env,
          PLATFORM_POSTGRESQL_MIGRATION_URL: connectionString,
        },
      },
      (error, stdout, stderr) => {
        if (error !== null) {
          reject(new Error(`migration application failed with output ${stdout}${stderr}`));
          return;
        }
        resolve({ stdout, stderr });
      },
    );
  });
}

test(
  "the explicit application applies the closed PostgreSQL 18 catalog idempotently",
  { skip: baseUrl === undefined ? "BPMN_TEST_POSTGRES_URL is not set" : false },
  async () => {
    assert.ok(baseUrl !== undefined);
    const databaseName = `bpmn_platform_migrate_${process.pid}_${randomUUID().replaceAll("-", "")}`;
    const databaseUrl = new URL(baseUrl);
    databaseUrl.pathname = `/${databaseName}`;
    const admin = runtime(baseUrl, "bpmn-platform-migration-test-admin");
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });

    try {
      const first = await runMigrationApplication(databaseUrl.toString());
      assert.deepEqual(first, {
        stdout: `${expectedMigrationNames.length} PostgreSQL migrations are applied.\n`,
        stderr: "",
      });

      const database = runtime(
        databaseUrl.toString(),
        "bpmn-platform-migration-test-verifier",
      );
      try {
        const version = await database.query<
          Readonly<Record<string, unknown>> & Readonly<{ server_version_num: string }>
        >({ text: "SHOW server_version_num" });
        assert.match(version.rows[0]?.server_version_num ?? "", /^18[0-9]{4}$/u);

        const applied = await database.query<
          Readonly<Record<string, unknown>> & Readonly<{ name: string }>
        >({
          text: 'SELECT name FROM "bpmn_platform_meta"."schema_migrations" ORDER BY run_on, id',
        });
        assert.deepEqual(applied.rows.map(({ name }) => name), expectedMigrationNames);

        const schemaEpoch = await database.query<
          Readonly<Record<string, unknown>> & Readonly<{ epoch: number }>
        >({
          text: `
            SELECT epoch
            FROM "bpmn_platform_meta"."schema_epoch"
            WHERE singleton = true
          `,
        });
        assert.deepEqual(schemaEpoch.rows, [{ epoch: platformSchemaEpoch }]);

        const scheduleLocatorColumns = await database.query<
          Readonly<Record<string, unknown>> & Readonly<{ column_name: string }>
        >({
          text: `
            SELECT column_name
            FROM information_schema.columns
            WHERE table_schema = 'bpmn_platform'
              AND table_name = 'definition_schedules'
              AND column_name IN (
                'execution_workflow_id',
                'first_run_id',
                'process_locator'
              )
            ORDER BY column_name
          `,
        });
        assert.deepEqual(
          scheduleLocatorColumns.rows.map(({ column_name }) => column_name),
          ["process_locator"],
        );

        const scheduleOccurrenceColumns = await database.query<
          Readonly<Record<string, unknown>> & Readonly<{
            column_name: string;
            is_nullable: string;
          }>
        >({
          text: `
            SELECT column_name, is_nullable
            FROM information_schema.columns
            WHERE table_schema = 'bpmn_platform'
              AND table_name = 'definition_schedules'
              AND column_name IN (
                'activation_at',
                'configured_workflow_id_base',
                'refusal_code',
                'timer_duration_ms'
              )
            ORDER BY column_name
          `,
        });
        assert.deepEqual(
          scheduleOccurrenceColumns.rows.map(({ column_name, is_nullable }) => ({
            column_name,
            is_nullable,
          })),
          [
            { column_name: "refusal_code", is_nullable: "YES" },
            { column_name: "timer_duration_ms", is_nullable: "YES" },
          ],
        );

        const relations = await database.query<
          Readonly<Record<string, unknown>> & Readonly<{
            relation_name: string;
            resolved_name: string | null;
          }>
        >({
          text: `
            SELECT relation_name, to_regclass(relation_name)::text AS resolved_name
            FROM unnest($1::text[]) AS relation_name
            ORDER BY relation_name
          `,
          values: [[...requiredRelations]],
        });
        assert.deepEqual(
          relations.rows.map(({ relation_name, resolved_name }) => ({
            relation_name,
            resolved_name,
          })),
          [...requiredRelations]
            .sort()
            .map((relationName) => ({
              relation_name: relationName,
              resolved_name: relationName,
            })),
        );
      } finally {
        await database.close();
      }

      const second = await runMigrationApplication(databaseUrl.toString());
      assert.deepEqual(second, first);
    } finally {
      await admin.query({ text: `DROP DATABASE "${databaseName}" WITH (FORCE)` });
      await admin.close();
    }
  },
);
