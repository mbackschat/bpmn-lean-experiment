import type { Server } from "node:http";

export interface CloseableResource {
  close(): void | Promise<void>;
}

export interface PlatformServerRuntime {
  listen(): Promise<string>;
  close(): Promise<void>;
}

/** Owns the socket and composed resource lifecycle after wiring completes. */
export class NodePlatformServerRuntime implements PlatformServerRuntime {
  readonly #server: Server;
  readonly #resources: ReadonlyArray<CloseableResource>;
  readonly #host: string;
  readonly #port: number;
  readonly #publicOrigin: string;
  readonly #prepare: () => Promise<void>;
  #listenPromise: Promise<string> | null = null;
  #closePromise: Promise<void> | null = null;

  constructor(
    server: Server,
    resources: ReadonlyArray<CloseableResource>,
    options: Readonly<{
      host: string;
      port: number;
      publicOrigin: string;
    }>,
    /** What is done before the server accepts anybody. */
    prepare: () => Promise<void> = async () => undefined,
  ) {
    this.#server = server;
    this.#resources = [...resources];
    this.#host = options.host;
    this.#port = options.port;
    this.#publicOrigin = options.publicOrigin;
    this.#prepare = prepare;
  }

  listen(): Promise<string> {
    if (this.#closePromise !== null) {
      return Promise.reject(new Error("platform server runtime is closed"));
    }
    this.#listenPromise ??= this.#prepare().then(async () => await listenOnce(
      this.#server,
      this.#host,
      this.#port,
      this.#publicOrigin,
    ));
    return this.#listenPromise;
  }

  close(): Promise<void> {
    this.#closePromise ??= closeRuntime(this.#server, this.#listenPromise, this.#resources);
    return this.#closePromise;
  }
}

async function listenOnce(
  server: Server,
  host: string,
  port: number,
  publicOrigin: string,
): Promise<string> {
  await new Promise<void>((resolve, reject) => {
    const onError = (error: Error): void => {
      server.off("listening", onListening);
      reject(error);
    };
    const onListening = (): void => {
      server.off("error", onError);
      resolve();
    };
    server.once("error", onError);
    server.once("listening", onListening);
    server.listen(port, host);
  });
  return publicOrigin;
}

async function closeRuntime(
  server: Server,
  listening: Promise<unknown> | null,
  resources: ReadonlyArray<CloseableResource>,
): Promise<void> {
  try {
    // A server that is still binding cannot be closed yet and would go on to listen. Whoever called `listen` is told its failure.
    await listening?.catch(() => undefined);
    if (server.listening) {
      await new Promise<void>((resolve, reject) => {
        server.close((error) => error === undefined ? resolve() : reject(error));
      });
    }
  } finally {
    await closeResources(resources);
  }
}

/** Ends a failed start: closes what it opened and rejects with its error, beside the closing's own where that fails too. */
export async function closeAfterFailure(
  error: unknown,
  close: () => Promise<void>,
): Promise<never> {
  try {
    await close();
  } catch (closeError: unknown) {
    throw new AggregateError([error, closeError], "Platform server and cleanup both failed");
  }
  throw error;
}

export async function closeResources(
  resources: ReadonlyArray<CloseableResource>,
): Promise<void> {
  const failures: unknown[] = [];
  for (const resource of resources.toReversed()) {
    try {
      await resource.close();
    } catch (error: unknown) {
      failures.push(error);
    }
  }
  if (failures.length > 0) throw failures[0];
}
