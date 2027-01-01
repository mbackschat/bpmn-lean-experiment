// What the tests of the Compose stack and of the launcher ask: Docker, and the page at each address of this runner.
import { spawn } from "node:child_process";
import { networkInterfaces } from "node:os";

/** An address of this runner at which another computer would reach it, so none of Docker's own networks. */
export const outside = Object.entries(networkInterfaces())
  .flatMap(([name, found]) => /^(?:lo|docker|br-|veth)/u.test(name) ? [] : found)
  .find(({ family, internal }) => family === "IPv4" && !internal).address;

/** Runs a command whose environment has `settings` besides its own, writes what it prints to the log as well, and ends it after eight minutes. */
export function run(command, args, settings = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(command, args, { env: { ...process.env, ...settings }, stdio: ["ignore", "pipe", "pipe"], timeout: 480_000 });
    let text = "";
    let printed = "";
    child.stdout.setEncoding("utf8").on("data", (part) => { printed += part; text += part; });
    child.stderr.setEncoding("utf8").on("data", (part) => { text += part; });
    child.once("error", reject);
    child.once("close", (status, signal) => {
      console.log(`$ ${[command, ...args].join(" ")} ${JSON.stringify(settings)}\n${text}`);
      resolve({ status: status ?? signal, text, printed: printed.trim() });
    });
  });
}

/** The status and the body of an answer, or the system's code where nothing answers. */
export async function ask(path, address = "127.0.0.1", method = "GET") {
  try {
    const response = await fetch(`http://${address}:3000${path}`, { method, signal: AbortSignal.timeout(40_000) });
    return { status: response.status, body: await response.text(), cache: response.headers.get("cache-control") };
  } catch (error) {
    return { status: error.cause?.code ?? error.name };
  }
}

/** Asks until the answer has this status, for two minutes at most, and gives the last answer. */
export async function askUntil(status, path) {
  let answer;
  for (let tries = 0; tries < 60; tries += 1) {
    answer = await ask(path);
    if (answer.status === status) break;
    await new Promise((resolve) => { setTimeout(resolve, 2_000); });
  }
  return answer;
}
