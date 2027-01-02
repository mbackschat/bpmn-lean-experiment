/**
 * How a process is told to reach a secured server (`temporal-server.ts`): what the settings mean, that a wrong or half one ends the
 * process before it connects, and that no refusal shows a value, a path or a file's content. That both of the SDK's connections
 * work with it shows `secured-connection.temporal-test.ts`.
 */
import assert from "node:assert/strict";
import { X509Certificate, generateKeyPairSync } from "node:crypto";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import path from "node:path";
import { after, before, test } from "node:test";
import { rootCertificates } from "node:tls";
import { inspect } from "node:util";

import { testCertificates, type TestCertificates } from "./fixtures/test-certificates.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { TemporalSettingsError, connectionSecurity, readTemporalTls } = await load("temporal-server") as typeof import("../src/temporal-server.ts");
const { connectWorker } = await load("worker-connection") as typeof import("../src/worker-connection.ts");
const { createHostClientRuntime } = await load("host-runtime") as typeof import("../src/host-runtime.ts");

const secret = "SECRET-7f3a";
const address = { BPMN_TEMPORAL_ADDRESS: "temporal:7233" };
const read = (settings: Readonly<Record<string, string>>) =>
  readTemporalTls(Object.fromEntries(Object.entries(settings).map(([name, value]) => [`BPMN_TEMPORAL_${name}`, value])), "BPMN_TEMPORAL_");

let certificates: TestCertificates;
/** A file with `content` whose name holds the secret. */
let fileWith: (name: string, content: string) => Promise<string>;

before(async () => {
  certificates = await testCertificates();
  const directory = path.join(certificates.directory, secret);
  await mkdir(directory);
  fileWith = async (name, content) => {
    const file = path.join(directory, name);
    await writeFile(file, content);
    return file;
  };
});
after(async () => { await certificates.end(); });

/** The one line `refused` is told, which shows nothing of the secret, wherever a logger looks. */
function told(refused: () => unknown): string {
  try {
    refused();
  } catch (error) {
    assert.ok(error instanceof TemporalSettingsError, String(error));
    assert.equal(inspect(error, { depth: 9, showHidden: true }).includes(secret), false, inspect(error));
    assert.equal(error.message.includes("\n"), false);
    assert.equal(error.cause, undefined);
    return error.message;
  }
  return assert.fail("it was taken");
}

test("an address needs a word on TLS, and without either the server is this computer's", () => {
  assert.equal(read({}), null);
  assert.equal(read({ TLS: "off" }), null);
  assert.equal(read({ ADDRESS: "temporal:7233", TLS: "off" }), null);
  assert.deepEqual(read({ TLS: "on" }), {});
  assert.equal(told(() => readTemporalTls({ PLATFORM_TEMPORAL_ADDRESS: secret }, "PLATFORM_TEMPORAL_")),
    "PLATFORM_TEMPORAL_TLS must be on or off, since PLATFORM_TEMPORAL_ADDRESS names a server");
  for (const value of ["", "ON", "true", "on ", secret]) assert.match(told(() => read({ TLS: value })), /^BPMN_TEMPORAL_TLS must be on or off/u);
});

test("an address is a host and a port, not a URL", () => {
  for (const value of [`https://${secret}:7233`, `${secret}:7233/`, `${secret}:port`, `${secret}:7233:7233`, `${secret}:`, `::1:7233`, `${secret}@temporal:7233`, "temporal:0", "temporal:65536", ""]) {
    for (const TLS of ["on", "off"]) assert.equal(told(() => read({ ADDRESS: value, TLS })), "BPMN_TEMPORAL_ADDRESS must be host:port with a port from 1 to 65535, without https://, a path or a name before an @");
  }
  for (const value of ["temporal", "temporal:7233", "10.0.0.1:7233", "temporal:65535", "[::1]:7233", "[::1]"]) assert.equal(read({ ADDRESS: value, TLS: "off" }), null, value);
});

test("a Task Queue that no Worker can serve is refused with its setting's name and without its value", () => {
  for (const [value, rule] of [[`__temporal_${secret}`, /reserved by Temporal$/u], [secret.repeat(255), /at most 255 bytes$/u], [`["bpmn-lean-script","${secret}"]`, /that of its Scripts$/u]] as const) {
    const sentence = told(() => read({ TASK_QUEUE: value }));
    assert.match(sentence, /^BPMN_TEMPORAL_TASK_QUEUE: the engine's Task Queue must /u);
    assert.match(sentence, rule);
  }
  assert.equal(read({ TASK_QUEUE: "bpmn-semantic" }), null);
});

test("a client certificate that has expired is refused by its date", (context) => {
  const { certFile, keyFile } = certificates.client;
  const pair = { TLS: "on", TLS_CERT_FILE: certFile, TLS_KEY_FILE: keyFile };
  assert.notEqual(read(pair), null);
  context.mock.timers.enable({ apis: ["Date"], now: Date.now() + 2 * 86_400_000 });
  assert.match(told(() => read(pair)), /^BPMN_TEMPORAL_TLS_CERT_FILE names a certificate that expired on \d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.000Z$/u);
});

test("the settings name files, which stay where they are", async () => {
  const { authority, client } = certificates;
  const key = await fileWith("api-key", `${secret}\n`);
  const tls = readTemporalTls({ ...address, BPMN_TEMPORAL_TLS: "on", BPMN_TEMPORAL_TLS_CA_FILE: authority.certFile, BPMN_TEMPORAL_TLS_SERVER_NAME: "temporal.test",
    BPMN_TEMPORAL_TLS_CERT_FILE: client.certFile, BPMN_TEMPORAL_TLS_KEY_FILE: client.keyFile, BPMN_TEMPORAL_API_KEY_FILE: key }, "BPMN_TEMPORAL_");
  assert.deepEqual(tls, { caFile: authority.certFile, serverName: "temporal.test", clientCertificate: client, apiKeyFile: key });
  const { tls: given, apiKey } = connectionSecurity(tls);
  assert.deepEqual([given?.serverNameOverride, apiKey], ["temporal.test", secret]);
  for (const [content, file] of [[given?.serverRootCACertificate, authority.certFile], [given?.clientCertPair?.crt, client.certFile], [given?.clientCertPair?.key, client.keyFile]] as const) {
    assert.equal(Buffer.from(content ?? []).equals(await readFile(file)), true, path.basename(file));
  }
  assert.deepEqual(connectionSecurity(null), {});
});

test("without a CA of its own, either connection is given Node's list", () => {
  const { tls } = connectionSecurity({});
  const given = Buffer.from(tls?.serverRootCACertificate ?? []).toString().match(/-----BEGIN[\s\S]+?-----END CERTIFICATE-----/gu) ?? [];
  const fingerprints = new Set(given.map((pem) => new X509Certificate(pem).fingerprint256));
  assert.deepEqual(rootCertificates.filter((pem) => !fingerprints.has(new X509Certificate(pem).fingerprint256)), []);
});

test("a setting that TLS=off would leave without effect, half a pair and an unknown name are refused", () => {
  for (const name of ["TLS_CA_FILE", "TLS_SERVER_NAME", "TLS_CERT_FILE", "TLS_KEY_FILE", "API_KEY_FILE"]) {
    assert.equal(told(() => read({ ADDRESS: "a", TLS: "off", [name]: secret })), `BPMN_TEMPORAL_${name} needs BPMN_TEMPORAL_TLS=on`);
    assert.equal(told(() => read({ [name]: secret })), `BPMN_TEMPORAL_${name} needs BPMN_TEMPORAL_TLS=on`);
    assert.match(told(() => read({ TLS: "on", [name]: " " })), new RegExp(`^BPMN_TEMPORAL_${name} `, "u"));
  }
  assert.equal(told(() => read({ TLS: "on", TLS_CERT_FILE: secret })), "BPMN_TEMPORAL_TLS_CERT_FILE needs BPMN_TEMPORAL_TLS_KEY_FILE beside it");
  assert.equal(told(() => read({ TLS: "on", TLS_KEY_FILE: secret })), "BPMN_TEMPORAL_TLS_KEY_FILE needs BPMN_TEMPORAL_TLS_CERT_FILE beside it");
  for (const name of ["API_KEY", "TLS_KEY", "TLS_CLIENT_CERT_PATH"]) {
    assert.match(told(() => read({ TLS: "on", [name]: secret })), new RegExp(`^BPMN_TEMPORAL_${name} is no setting.*BPMN_TEMPORAL_API_KEY_FILE`, "u"));
  }
});

test("a file that cannot do its work is refused by its setting's name", async () => {
  const { authority, client, oddClient, server } = certificates;
  const [empty, text, missing] = [await fileWith("empty", ""), await fileWith("text", secret), path.join(certificates.directory, secret, "missing")];
  const torn = await fileWith("torn", (await readFile(authority.certFile, "utf8")).replace(/\n[^\n]{20}/u, `\n${secret}`));
  const pair = (certFile: string, keyFile: string) => ({ TLS_CERT_FILE: certFile, TLS_KEY_FILE: keyFile });
  const locked = await fileWith("locked", generateKeyPairSync("ec", { namedCurve: "P-256" }).privateKey
    .export({ type: "pkcs8", format: "pem", cipher: "aes-256-cbc", passphrase: "locked" }).toString());
  for (const [settings, sentence] of [
    [{ TLS_CA_FILE: missing }, "TLS_CA_FILE names a file that cannot be read (ENOENT)"],
    [{ TLS_CA_FILE: certificates.directory }, "TLS_CA_FILE names a file that cannot be read (EISDIR)"],
    [{ TLS_CA_FILE: empty }, "TLS_CA_FILE names a file without a certificate in PEM form"],
    [{ TLS_CA_FILE: text }, "TLS_CA_FILE names a file without a certificate in PEM form"],
    [{ TLS_CA_FILE: torn }, "TLS_CA_FILE names a file with a certificate that cannot be read"],
    [{ TLS_CA_FILE: authority.keyFile }, "TLS_CA_FILE names a file without a certificate in PEM form"],
    [pair(missing, client.keyFile), "TLS_CERT_FILE names a file that cannot be read (ENOENT)"],
    [pair(client.keyFile, client.certFile), "TLS_CERT_FILE names a file without a certificate in PEM form"],
    [pair(client.certFile, text), "TLS_KEY_FILE names a file without a private key in PEM form that needs no passphrase"],
    [pair(client.certFile, locked), "TLS_KEY_FILE names a file without a private key in PEM form that needs no passphrase"],
    [pair(client.certFile, server.keyFile), "TLS_KEY_FILE names a private key that does not belong to the certificate of BPMN_TEMPORAL_TLS_CERT_FILE"],
    [pair(oddClient.certFile, oddClient.keyFile), "TLS_KEY_FILE names a private key of a kind that a Worker cannot use; RSA, Ed25519 and ECDSA on P-256 or P-384 work"],
    [{ API_KEY_FILE: missing }, "API_KEY_FILE names a file that cannot be read (ENOENT)"],
    ...await Promise.all(["", "\n", `${secret} b`, `${secret}\n\n`, `${secret}\nb`, `${secret}ä`].map(async (content, index) =>
      [{ API_KEY_FILE: await fileWith(`key-${String(index)}`, content) }, "API_KEY_FILE names a file that is not one line of printable ASCII characters without a space"] as const)),
  ] as const) {
    assert.equal(told(() => read({ TLS: "on", ...settings })), `BPMN_TEMPORAL_${sentence}`);
  }
});

test("a process that names the files in its code is refused in the same way, before it connects", async () => {
  const tls = { apiKeyFile: await fileWith("spaced", `${secret} b`) };
  const sentence = "tls.apiKeyFile names a file that is not one line of printable ASCII characters without a space";
  assert.equal(told(() => createHostClientRuntime({ address: "127.0.0.1:1", tls, namespace: "n", taskQueue: "q", connectTimeoutMs: 1 })), sentence);
  const failure = await connectWorker({ address: "127.0.0.1:1", tls }).then(() => assert.fail("it connected"), (error: unknown) => error);
  assert.equal(told(() => { throw failure; }), sentence);
});
