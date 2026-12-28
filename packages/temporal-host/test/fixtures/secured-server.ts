/**
 * A door with a lock before a server that has none: the pinned development server speaks neither TLS nor asks who calls
 * (Temporal CLI 1.8.1, `server start-dev`). It takes calls by TLS only from whoever shows a client certificate of its CA, refuses
 * those without its API key as a server's authorizer does, and passes the others on. A call is one HTTP/2 stream with trailers,
 * which is all it knows of gRPC.
 */
import { once } from "node:events";
import { readFile } from "node:fs/promises";
import { connect, createSecureServer, type Http2Session, type IncomingHttpHeaders, type OutgoingHttpHeaders, type ServerHttp2Stream } from "node:http2";
import type { AddressInfo } from "node:net";

import type { TestCertificates } from "./test-certificates.ts";

/** gRPC's UNAUTHENTICATED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const unauthenticated = "16";

export interface SecuredServer {
  readonly address: string;
  /** The calls passed on, by gRPC method. */
  readonly passed: ReadonlyMap<string, number>;
  /** Why callers were turned away, which may show a moment after they know it: OpenSSL's code of a failed handshake, or `UNAUTHENTICATED`. */
  readonly refusals: readonly string[];
  end(): Promise<void>;
}

/** Listens before the server at `address`, in the clear, until `end`. */
export async function securedServer(address: string, { authority, server: own }: TestCertificates, apiKey: string): Promise<SecuredServer> {
  const passed = new Map<string, number>();
  const sessions = new Set<Http2Session>();
  const refusals: string[] = [];
  const [key, cert, ca] = await Promise.all([own.keyFile, own.certFile, authority.certFile].map((file) => readFile(file)));
  const door = createSecureServer({ key: key!, cert: cert!, ca: ca!, requestCert: true, rejectUnauthorized: true });
  door.on("tlsClientError", (error: NodeJS.ErrnoException) => { refusals.push(error.code ?? error.message); });
  door.on("session", (caller) => {
    const behind = connect(`http://${address}`);
    for (const [session, other] of [[caller, behind], [behind, caller]] as const) {
      sessions.add(session);
      session.on("error", () => { other.destroy(); });
      session.on("close", () => {
        sessions.delete(session);
        other.destroy();
      });
    }
    caller.on("stream", (call: ServerHttp2Stream, headers: IncomingHttpHeaders) => {
      call.on("error", () => undefined);
      if (headers.authorization !== `Bearer ${apiKey}`) {
        refusals.push("UNAUTHENTICATED");
        call.respond({ ":status": 200, "content-type": "application/grpc", "grpc-status": unauthenticated, "grpc-message": "Request unauthorized." }, { endStream: true });
        return;
      }
      if (behind.destroyed) {
        call.close();
        return;
      }
      const method = String(headers[":path"]);
      passed.set(method, (passed.get(method) ?? 0) + 1);
      passOn(call, headers, behind);
    });
  });
  door.listen(0, "127.0.0.1");
  await once(door, "listening");
  return {
    address: `127.0.0.1:${String((door.address() as AddressInfo).port)}`,
    passed,
    refusals,
    end: async () => {
      const closed = once(door, "close");
      door.close();
      for (const session of sessions) session.destroy();
      await closed;
    },
  };
}

function passOn(call: ServerHttp2Stream, { ":authority": _authority, ":scheme": _scheme, ...headers }: IncomingHttpHeaders, behind: ReturnType<typeof connect>): void {
  const asked = behind.request(headers as OutgoingHttpHeaders, { endStream: false });
  let trailers: OutgoingHttpHeaders = {};
  asked.on("error", () => { call.close(); });
  asked.on("close", () => { if (!call.closed && asked.rstCode !== 0) call.close(asked.rstCode); });
  // A caller that gives up, as one whose Worker stops polling, takes its call back from the server too.
  call.on("close", () => { if (!asked.closed) asked.close(call.rstCode); });
  asked.on("trailers", (given) => { trailers = { ...given }; });
  asked.on("response", ({ ":status": status, ...given }) => {
    // An answer may already be on its way to a caller that has given up.
    if (call.closed || call.destroyed) return;
    call.on("wantTrailers", () => { call.sendTrailers(trailers); });
    call.respond({ ...given, ":status": status! }, { waitForTrailers: true });
    asked.pipe(call);
  });
  call.pipe(asked);
}
