/**
 * How a process reaches its Temporal server: in the clear, or by TLS with an own CA, a client certificate or an API key.
 *
 * What a process holds and passes on names files and never what is in them, so a configuration can be copied or logged. The
 * files are read here alone, checked as far as this side can judge them, and given to the SDK as it takes them. A refusal
 * names the setting and shows neither its value, in which somebody may have put the key itself, nor its path, nor the system's
 * error, which quotes that path. The checks are ours because the SDK's own are late or say too much (1.27.0): the client's gRPC
 * library quotes a malformed API key in its error (`metadata.ts`, `validate`), the Worker's Core leaves one out without a word
 * (`sdk-core/crates/client/src/lib.rs`), and Node takes a CA file without a certificate.
 *
 * A changed file is read at the next start. The SDK can give a running connection another API key, but no other certificate, so
 * both are replaced by a restart, which stops nobody as long as the server takes old and new alike and another process serves.
 */
import { X509Certificate, createPrivateKey, type KeyObject } from "node:crypto";
import { readFileSync } from "node:fs";
import { getCACertificates } from "node:tls";

import { engineQueueRefusal } from "./handler-queue.js";

/** A connection by TLS. An API key is therefore never sent in the clear. */
export interface TemporalTls {
  /** The CAs that may have signed the server's certificate, in PEM form. Without it those that Node trusts, `NODE_EXTRA_CA_CERTS` included. */
  readonly caFile?: string;
  /** The name in the server's certificate, if that is not the address's. */
  readonly serverName?: string;
  /** What this process shows a server that asks for it, in PEM form, the key without a passphrase. */
  readonly clientCertificate?: Readonly<{ certFile: string; keyFile: string }>;
  /** The API key, in a file of one line. */
  readonly apiKeyFile?: string;
}

export interface TemporalServer {
  /** Host and port. */
  readonly address: string;
  /** `null` for a connection in the clear. */
  readonly tls: TemporalTls | null;
}

/** A connection's settings that cannot work. The message names the setting and quotes nothing of it, so it may be shown. */
export class TemporalSettingsError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "TemporalSettingsError";
  }
}

/** What both of the SDK's connections take. */
export interface ConnectionSecurity {
  readonly tls?: {
    readonly serverRootCACertificate: Uint8Array;
    readonly serverNameOverride?: string;
    readonly clientCertPair?: { readonly crt: Uint8Array; readonly key: Uint8Array };
  };
  readonly apiKey?: string;
}

const settingNames = {
  caFile: "TLS_CA_FILE", serverName: "TLS_SERVER_NAME", certFile: "TLS_CERT_FILE", keyFile: "TLS_KEY_FILE", apiKeyFile: "API_KEY_FILE",
} as const;
type Part = keyof typeof settingNames;
const parts = Object.keys(settingNames) as readonly Part[];

/** What the SDK takes for an address: without a port it takes 7233, and an IPv6 address stands in brackets. A name before an `@` has no meaning there, and may be a secret that the SDK would quote. */
const hostAndPort = /^(?:\[[0-9a-fA-F.:]+\]|[^:/@\s[\]]+)(?::(?<port>\d{1,5}))?$/u;

function isHostAndPort(address: string): boolean {
  const read = hostAndPort.exec(address);
  const port = Number(read?.groups?.port ?? 7233);
  return read !== null && port >= 1 && port <= 65_535;
}

/** Whose settings: the Workers' or the platform's. */
export type TemporalSettingsPrefix = "BPMN_TEMPORAL_" | "PLATFORM_TEMPORAL_";

/** The names `readTemporalTls` reads beside the address. */
export const temporalTlsSettings = (prefix: TemporalSettingsPrefix): readonly string[] =>
  [`${prefix}TLS`, ...parts.map((part) => `${prefix}${settingNames[part]}`)];

/**
 * The settings of `environment` whose names begin with `prefix`, their files checked: `TLS`, which is `on` or `off` and may be
 * left out only as long as `ADDRESS` is, and with `on` the four files and the server's name, all optional. It also refuses an `ADDRESS` and
 * a `TASK_QUEUE` that cannot work, which whoever reads the settings takes as they are: the SDK's own refusals come later and quote them.
 */
export function readTemporalTls(environment: Readonly<Record<string, string | undefined>>, prefix: TemporalSettingsPrefix): TemporalTls | null {
  const name = (part: Part): string => `${prefix}${settingNames[part]}`;
  const known = temporalTlsSettings(prefix);
  const unknown = Object.keys(environment).sort().find((key) => environment[key] !== undefined && !known.includes(key) &&
    (key.startsWith(`${prefix}TLS`) || key.startsWith(`${prefix}API_KEY`)));
  if (unknown !== undefined) throw new TemporalSettingsError(`${unknown} is no setting; those of a secured connection are ${new Intl.ListFormat("en").format(known)}`);
  const address = environment[`${prefix}ADDRESS`];
  if (address !== undefined && !isHostAndPort(address)) throw new TemporalSettingsError(`${prefix}ADDRESS must be host:port with a port from 1 to 65535, without https://, a path or a name before an @`);
  const queue = environment[`${prefix}TASK_QUEUE`];
  const queueRefusal = queue === undefined ? null : engineQueueRefusal(queue);
  if (queueRefusal !== null) throw new TemporalSettingsError(`${prefix}TASK_QUEUE: ${queueRefusal}`);
  const mode = environment[`${prefix}TLS`];
  if (mode !== "on") {
    if (mode !== "off" && (mode !== undefined || address !== undefined)) {
      throw new TemporalSettingsError(`${prefix}TLS must be on or off${mode === undefined ? `, since ${prefix}ADDRESS names a server` : ""}`);
    }
    const idle = parts.find((part) => environment[name(part)] !== undefined);
    if (idle !== undefined) throw new TemporalSettingsError(`${name(idle)} needs ${prefix}TLS=on`);
    return null;
  }
  const given = (part: Part): string | undefined => {
    const value = environment[name(part)];
    if (value !== undefined && (value === "" || value.trim() !== value || !value.isWellFormed())) {
      throw new TemporalSettingsError(`${name(part)} must be an exact well-formed nonempty string`);
    }
    return value;
  };
  const [caFile, serverName, certFile, keyFile, apiKeyFile] = parts.map(given);
  for (const [half, other, missing] of [["certFile", "keyFile", keyFile], ["keyFile", "certFile", certFile]] as const) {
    if (given(half) !== undefined && missing === undefined) throw new TemporalSettingsError(`${name(half)} needs ${name(other)} beside it`);
  }
  const tls: TemporalTls = {
    ...caFile === undefined ? {} : { caFile },
    ...serverName === undefined ? {} : { serverName },
    ...certFile === undefined || keyFile === undefined ? {} : { clientCertificate: { certFile, keyFile } },
    ...apiKeyFile === undefined ? {} : { apiKeyFile },
  };
  connectionSecurity(tls, name);
  return tls;
}

function privateKeyOf(pem: Buffer): KeyObject | null {
  try {
    return createPrivateKey(pem);
  } catch {
    return null;
  }
}

/** The names of a process that writes its options in code. */
const optionNames = { caFile: "tls.caFile", serverName: "tls.serverName", certFile: "tls.clientCertificate.certFile", keyFile: "tls.clientCertificate.keyFile",
  apiKeyFile: "tls.apiKeyFile" } as const satisfies Record<Part, string>;

/** Whether the TLS library of the Worker's Core can sign with `key`; with one on P-521 the platform would connect and its Workers would not (tried with 1.27.0). */
const serves = ({ asymmetricKeyType: type, asymmetricKeyDetails: details }: KeyObject): boolean =>
  type === "rsa" || type === "ed25519" || type === "ec" && ["prime256v1", "secp384r1"].includes(details?.namedCurve ?? "");

/** What the SDK is given for `tls`, read from its files now. A `TemporalSettingsError` names what cannot work by `name`. */
export function connectionSecurity(tls: TemporalTls | null, name: (part: Part) => string = (part) => optionNames[part]): ConnectionSecurity {
  if (tls === null) return {};
  const refuse = (part: Part, what: string): never => { throw new TemporalSettingsError(`${name(part)} names a ${what}`); };
  const contentOf = (part: Part, file: string): Buffer => {
    try {
      return readFileSync(file);
    } catch (error) {
      return refuse(part, `file that cannot be read (${(error as NodeJS.ErrnoException).code ?? "unknown"})`);
    }
  };
  /** The content of a file of certificates, and the first of them. */
  const certificatesOf = (part: Part, file: string): readonly [Buffer, X509Certificate] => {
    const content = contentOf(part, file);
    const found = content.toString("latin1").match(/-----BEGIN CERTIFICATE-----[\s\S]*?-----END CERTIFICATE-----/gu) ?? [];
    let certificates: readonly X509Certificate[] = [];
    try {
      certificates = found.map((pem) => new X509Certificate(pem));
    } catch {
      refuse(part, "file with a certificate that cannot be read");
    }
    return [content, certificates[0] ?? refuse(part, "file without a certificate in PEM form")];
  };
  const { caFile, serverName, clientCertificate, apiKeyFile } = tls;
  // The client would trust Node's CAs and the Worker the operating system's, which a slim container image may not have.
  const serverRootCACertificate = caFile === undefined ? Buffer.from(getCACertificates("default").map((pem) => `${pem}\n`).join("")) : certificatesOf("caFile", caFile)[0];
  let clientCertPair: { crt: Buffer; key: Buffer } | undefined;
  if (clientCertificate !== undefined) {
    const [crt, certificate] = certificatesOf("certFile", clientCertificate.certFile);
    // The server's refusal reaches a Worker as a connection that was reset, and a client as one that never came about.
    const until = certificate.validToDate;
    if (until.getTime() <= Date.now()) refuse("certFile", `certificate that expired on ${until.toISOString()}`);
    const key = contentOf("keyFile", clientCertificate.keyFile);
    const privateKey = privateKeyOf(key) ?? refuse("keyFile", "file without a private key in PEM form that needs no passphrase");
    if (!certificate.checkPrivateKey(privateKey)) refuse("keyFile", `private key that does not belong to the certificate of ${name("certFile")}`);
    if (!serves(privateKey)) refuse("keyFile", "private key of a kind that a Worker cannot use; RSA, Ed25519 and ECDSA on P-256 or P-384 work");
    clientCertPair = { crt, key };
  }
  let apiKey: string | undefined;
  if (apiKeyFile !== undefined) {
    apiKey = contentOf("apiKeyFile", apiKeyFile).toString("latin1").replace(/\r?\n$/u, "");
    if (!/^[\x21-\x7e]+$/u.test(apiKey)) refuse("apiKeyFile", "file that is not one line of printable ASCII characters without a space");
  }
  return {
    tls: { serverRootCACertificate, ...serverName === undefined ? {} : { serverNameOverride: serverName }, ...clientCertPair === undefined ? {} : { clientCertPair } },
    ...apiKey === undefined ? {} : { apiKey },
  };
}
