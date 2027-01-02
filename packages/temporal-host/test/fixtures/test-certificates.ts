/**
 * Certificates and keys that live only as long as the test that asks for them: `openssl`, a program of the hosted runner's image
 * and of macOS, writes them to a directory of their own, and `end` removes it. None is in the repository.
 */
import { execFile } from "node:child_process";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { promisify } from "node:util";

const run = promisify(execFile);

/** The name in the server's certificate, which is not the address the tests connect to. */
export const certifiedName = "temporal.test";

const extensions = `[req]
distinguished_name = name
[name]
[authority]
basicConstraints = critical, CA:TRUE
keyUsage = critical, keyCertSign
subjectKeyIdentifier = hash
[server]
basicConstraints = critical, CA:FALSE
extendedKeyUsage = serverAuth
subjectAltName = DNS:${certifiedName}
[client]
basicConstraints = critical, CA:FALSE
extendedKeyUsage = clientAuth
subjectAltName = DNS:client.test
`;

export interface Pair {
  readonly certFile: string;
  readonly keyFile: string;
}

export interface TestCertificates {
  readonly directory: string;
  /** Signed `server` and `client`. */
  readonly authority: Pair;
  readonly server: Pair;
  readonly client: Pair;
  /** A client's too, whose key is on a curve that the Worker's TLS library does not know. */
  readonly oddClient: Pair;
  /** Signed nothing the server knows. */
  readonly stranger: Pair;
  end(): Promise<void>;
}

export async function testCertificates(): Promise<TestCertificates> {
  const directory = await mkdtemp(path.join(tmpdir(), "bpmn-lean-certificates-"));
  const end = (): Promise<void> => rm(directory, { recursive: true, force: true });
  try {
    const config = path.join(directory, "openssl.cnf");
    await writeFile(config, extensions);
    const made = async (name: string, kind: "authority" | "server" | "client", by?: Pair, key: readonly string[] = ["rsa:2048"]): Promise<Pair> => {
      const pair = { certFile: path.join(directory, `${name}.pem`), keyFile: path.join(directory, `${name}.key`) };
      await run("openssl", ["req", "-x509", "-newkey", ...key, "-nodes", "-days", "1", "-config", config, "-extensions", kind, "-subj", `/CN=${name}`,
        "-keyout", pair.keyFile, "-out", pair.certFile, ...by === undefined ? [] : ["-CA", by.certFile, "-CAkey", by.keyFile]], { timeout: 20_000 });
      return pair;
    };
    const [authority, stranger] = [await made("authority", "authority"), await made("stranger", "authority")];
    return { directory, authority, stranger, server: await made("server", "server", authority), client: await made("client", "client", authority),
      oddClient: await made("odd-client", "client", authority, ["ec", "-pkeyopt", "ec_paramgen_curve:P-521"]), end };
  } catch (error) {
    await end();
    throw error;
  }
}
