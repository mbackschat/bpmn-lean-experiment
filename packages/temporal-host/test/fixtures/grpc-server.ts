/** A server that knows of gRPC only how to answer one unary request, for what the client's own connection does with its answers and its silence. */
import { createServer, type ServerHttp2Session, type ServerHttp2Stream } from "node:http2";
import type { AddressInfo, Server, Socket } from "node:net";

export interface GrpcServer {
  readonly address: string;
  /** The names of the methods that were asked, in their order. */
  readonly asked: readonly string[];
  close(): void;
}

export interface GrpcRequest {
  readonly method: string;
  readonly body: Buffer;
  /** Answers `message`, or fails with the gRPC status `code`. */
  readonly reply: (message: Buffer, code?: number) => void;
  /** Resets the connection it came by, which its caller is told as UNAVAILABLE; an orderly end would be INTERNAL (`@grpc/grpc-js` 1.14.5). */
  readonly drop: () => void;
  readonly stream: ServerHttp2Stream;
}

/** A length-delimited field of a protobuf message, or one that holds a number. */
export function field(number: number, content: Uint8Array | string | number): Buffer {
  if (typeof content === "number") return Buffer.of(number << 3, ...varint(content));
  const bytes = Buffer.from(content as string);
  return Buffer.concat([Buffer.of(number << 3 | 2, ...varint(bytes.length)), bytes]);
}

function varint(value: number): number[] {
  const bytes: number[] = [];
  for (let rest = value; bytes.length === 0 || rest > 0; rest = Math.floor(rest / 128)) bytes.push(rest % 128 + (rest >= 128 ? 128 : 0));
  return bytes;
}

/** `Payloads` that hold `value` alone. */
export const payloads = (value: unknown): Buffer =>
  field(1, Buffer.concat([field(1, Buffer.concat([field(1, "encoding"), field(2, "json/plain")])), field(2, JSON.stringify(value))]));

/** A `QueryWorkflowResponse` that answers `value`. */
export const queryAnswer = (value: unknown): Buffer => field(1, payloads(value));

/** Listens at `port`, by default a free one, and hands every request to `answer`. */
export async function grpcServer(answer: (request: GrpcRequest) => void, port = 0): Promise<GrpcServer> {
  const asked: string[] = [];
  const sessions = new Set<ServerHttp2Session>();
  const server = createServer();
  server.on("session", (session) => { sessions.add(session); });
  server.on("stream", (stream: ServerHttp2Stream, { ":path": path }) => {
    const method = path!.slice(path!.lastIndexOf("/") + 1);
    asked.push(method);
    const body: Buffer[] = [];
    stream.on("error", () => undefined);
    stream.on("data", (part: Buffer) => { body.push(part); });
    stream.on("end", () => { answer({ method, body: Buffer.concat(body), stream, reply: (message, code = 0) => { reply(stream, message, code); }, drop: () => { (stream.session?.socket as Socket | undefined)?.resetAndDestroy(); } }); });
  });
  await new Promise<void>((resolve) => { server.listen(port, "127.0.0.1", resolve); });
  const address = `127.0.0.1:${String(((server as unknown as Server).address() as AddressInfo).port)}`;
  return { address, asked, close: () => { for (const session of sessions) session.destroy(); server.close(); } };
}

function reply(stream: ServerHttp2Stream, message: Buffer, code: number): void {
  if (stream.destroyed) return;
  stream.respond({ ":status": 200, "content-type": "application/grpc" }, { waitForTrailers: true });
  stream.on("wantTrailers", () => { stream.sendTrailers({ "grpc-status": String(code) }); });
  const head = Buffer.alloc(5);
  head.writeUInt32BE(message.length, 1);
  stream.end(code === 0 ? Buffer.concat([head, message]) : undefined);
}
