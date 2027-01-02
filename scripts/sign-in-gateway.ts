/**
 * The web server that stands in front of the platform's in a test: it knows who is signed in and tells the platform so with each request,
 * as the sign-in guide asks of a customer's own. It is for tests alone: its people sign in with a cookie that holds nothing but their name.
 */
import { Agent, createServer, request as sendRequest } from "node:http";
import type { IncomingMessage, ServerResponse } from "node:http";
import type { AddressInfo } from "node:net";

/** A request on its way to the platform, or the platform's answer on its way back, with its headers as they came. */
export type Passed = { path: string; status: number; headers: (readonly [name: string, value: string])[] };

/** What a gateway does wrong in a test, done to what it passes on after everything else. */
export type GatewayMistake = Readonly<{
  /** `came` is the visitor's request as it came. */
  request?: (passed: Passed, came: Passed) => void;
  answer?: (passed: Passed) => void;
  /** The body it has in the place of the platform's, by the status; `null` leaves the platform's. */
  ownPage?: (status: number) => string | null;
  largestBody?: number;
}>;

export type SignInGateway = Readonly<{
  /** The address that people use. */
  origin: string;
  close: () => Promise<void>;
}>;

export const gatewayHeaders = { secret: "Bpmn-Gateway-Secret", person: "Bpmn-Gateway-Person", groups: "Bpmn-Gateway-Groups" } as const;
const ofTheGateway: ReadonlySet<string> = new Set(Object.values(gatewayHeaders).map((name) => name.toLowerCase()));
/** Belong to one connection and not to what it carries. */
const ofOneConnection: ReadonlySet<string> = new Set(["connection", "keep-alive", "transfer-encoding"]);

/** What the gateway says of `person` to the platform. */
export function toldOf(secret: string, person: string, groups: readonly string[]): (readonly [name: string, value: string])[] {
  const bytes = (text: string): string => Buffer.from(text, "utf8").toString("latin1");
  return [[gatewayHeaders.secret, secret], [gatewayHeaders.person, bytes(person)], [gatewayHeaders.groups, bytes(JSON.stringify(groups))]];
}

/** Listens on this computer alone. `server` is asked for the platform's address with each request, since that server may start later. */
export async function startSignInGateway({ server, secret, people, mistake = {} }: Readonly<{
  server: () => string;
  secret: string;
  /** Who can sign in, each with their groups. */
  people: Readonly<Record<string, readonly string[]>>;
  mistake?: GatewayMistake;
}>): Promise<SignInGateway> {
  const agent = new Agent({ keepAlive: false });
  const pass = (incoming: IncomingMessage, outgoing: ServerResponse): void => {
    const came: Passed = { path: incoming.url ?? "/", status: 0, headers: pairsOf(incoming.rawHeaders) };
    const person = personOf(incoming.headers.cookie);
    const groups = person === null ? undefined : people[person];
    if (person === null || groups === undefined) {
      incoming.resume();
      // A program and a page that is open learn the end of a sign-in from a 401, and whoever opens a page is led to the sign-in.
      if (came.path.startsWith("/api/")) outgoing.writeHead(401).end();
      else outgoing.writeHead(302, { location: "/sign-in" }).end();
      return;
    }
    if (Number(incoming.headers["content-length"] ?? 0) > (mistake.largestBody ?? Infinity)) {
      incoming.resume();
      outgoing.writeHead(413, { "content-type": "text/html" }).end("<h1>413 Request Entity Too Large</h1>");
      return;
    }
    const passed: Passed = {
      ...came,
      headers: [...came.headers.filter(([name]) => !ofTheGateway.has(name.toLowerCase()) && !ofOneConnection.has(name.toLowerCase())), ...toldOf(secret, person, groups)],
    };
    mistake.request?.(passed, came);
    const { hostname, port } = new URL(server());
    const asked = sendRequest({ agent, hostname, port, method: incoming.method, path: passed.path, headers: passed.headers.flat() }, (answer) => {
      const status = answer.statusCode!;
      const back: Passed = { path: passed.path, status, headers: pairsOf(answer.rawHeaders).filter(([name]) => !ofOneConnection.has(name.toLowerCase())) };
      mistake.answer?.(back);
      const ownPage = mistake.ownPage?.(status) ?? null;
      if (ownPage !== null) {
        answer.resume();
        outgoing.writeHead(status, { "content-type": "text/html" }).end(ownPage);
        return;
      }
      outgoing.writeHead(status, back.headers.flat());
      answer.pipe(outgoing);
      answer.once("error", () => { outgoing.destroy(); });
    });
    asked.once("error", () => {
      if (outgoing.headersSent) outgoing.destroy();
      else outgoing.writeHead(502).end();
    });
    outgoing.once("close", () => {
      asked.destroy();
      // The platform can answer before it has the whole request, and the visitor's next one stands behind the rest.
      incoming.unpipe(asked).resume();
    });
    incoming.pipe(asked);
  };
  const gateway = createServer(pass);
  await new Promise<void>((resolve, reject) => { gateway.once("error", reject).listen(0, "127.0.0.1", resolve); });
  return {
    origin: `http://127.0.0.1:${String((gateway.address() as AddressInfo).port)}`,
    close: async () => {
      await new Promise<void>((resolve) => {
        gateway.close(() => { resolve(); });
        gateway.closeAllConnections();
      });
      agent.destroy();
    },
  };
}

function personOf(cookie: string | undefined): string | null {
  const value = /(?:^|; )signed-in=([^;]*)/u.exec(cookie ?? "")?.[1];
  return value === undefined ? null : decodeURIComponent(value);
}

function pairsOf(raw: readonly string[]): (readonly [string, string])[] {
  return raw.flatMap((name, index) => index % 2 === 0 ? [[name, raw[index + 1]!] as const] : []);
}
