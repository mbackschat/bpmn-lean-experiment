import pg from "pg";

import { ConnectionPlaces } from "./connection-places.js";
import type { ReadingPlaces } from "./connection-places.js";

export type PostgresqlRow = Readonly<Record<string, unknown>>;

export type PostgresqlQuery = Readonly<{
  text: string;
  values?: readonly unknown[];
  /** For a statement that depends on settings of its own transaction: a kept plan would outlive the settings that it was made under. */
  plannedAnew?: true;
}>;

export type PostgresqlQueryResult<Row extends PostgresqlRow> = Readonly<{
  rows: readonly Row[];
  rowCount: number | null;
}>;

export interface PostgresqlSession {
  query<Row extends PostgresqlRow = PostgresqlRow>(
    query: PostgresqlQuery,
  ): Promise<PostgresqlQueryResult<Row>>;
}

export interface PostgresqlRuntime extends PostgresqlSession {
  transaction<Result>(
    run: (session: PostgresqlSession) => Promise<Result>,
  ): Promise<Result>;
  withDedicatedSession<Result>(
    run: (session: PostgresqlSession) => Promise<Result>,
  ): Promise<Result>;
  databaseClockEpochMs(): Promise<number>;
  close(): Promise<void>;
}

export type PostgresqlRuntimeOptions = Readonly<{
  connectionString: string;
  applicationName: string;
  maxConnections: number;
  connectionTimeoutMs: number;
  idleTimeoutMs: number;
  queryTimeoutMs: number;
  statementTimeoutMs: number;
  lockTimeoutMs: number;
  idleInTransactionSessionTimeoutMs: number;
  /** For a server that people look at while others work with it. Without it every connection is there for everything. */
  readingPlaces?: ReadingPlaces;
}> & KeptPlansOption;

export type KeptPlansOption = Readonly<{
  /**
   * Each connection keeps the plans of its statements, where PostgreSQL otherwise plans each of them anew every time. From the sixth time on it may take one plan for
   * all values. So only a program may ask for it whose statements were tried with such a plan.
   */
  keepsPlans?: boolean;
}>;

/**
 * How many texts of statements keep their plans. A recovery Worker sends 118 again and again (hosted, 2027-01-02). A text that is written anew each time
 * would otherwise fill the memory that PostgreSQL has for the connection.
 */
export const mostKeptPlans = 300;

/** Raised before pool creation when a connection bound is absent or unsafe. */
export class InvalidPostgresqlRuntimeOptionsError extends Error {
  readonly option: keyof PostgresqlRuntimeOptions;

  constructor(option: keyof PostgresqlRuntimeOptions, reason: string) {
    super(`invalid PostgreSQL runtime option ${option}: ${reason}`);
    this.name = "InvalidPostgresqlRuntimeOptionsError";
    this.option = option;
  }
}

type DriverQueryResult = Readonly<{
  rows: readonly Record<string, unknown>[];
  rowCount: number | null;
}>;

type PoolClientLike = Readonly<{
  /** A statement with a name keeps its plan on this connection. The same name always comes with the same text. */
  query: (text: string, values?: unknown[], name?: string) => Promise<DriverQueryResult>;
  /** With an error the pool throws the connection away. */
  release: (error?: Error) => void;
  on: (event: "error", listener: (error: Error) => void) => unknown;
  off: (event: "error", listener: (error: Error) => void) => unknown;
}>;

export type PostgresqlPoolLike = Readonly<{
  connect: () => Promise<PoolClientLike>;
  end: () => Promise<void>;
}>;

export function createPostgresqlRuntimeWithPool(
  pool: PostgresqlPoolLike,
  { keepsPlans = false, readingPlaces, connectionTimeoutMs = 5_000 }: KeptPlansOption & Partial<Pick<PostgresqlRuntimeOptions, "connectionTimeoutMs" | "readingPlaces">> = {},
): PostgresqlRuntime {
  return new PoolBackedPostgresqlRuntime(pool, keepsPlans ? new Map() : null, readingPlaces === undefined ? null : new ConnectionPlaces(readingPlaces, connectionTimeoutMs));
}

export function createPostgresqlRuntime(
  options: PostgresqlRuntimeOptions,
): PostgresqlRuntime {
  validateOptions(options);
  const pool = new pg.Pool({
    connectionString: options.connectionString,
    application_name: options.applicationName,
    max: options.maxConnections,
    connectionTimeoutMillis: options.connectionTimeoutMs,
    idleTimeoutMillis: options.idleTimeoutMs,
    query_timeout: options.queryTimeoutMs,
    statement_timeout: options.statementTimeoutMs,
    lock_timeout: options.lockTimeoutMs,
    idle_in_transaction_session_timeout:
      options.idleInTransactionSessionTimeoutMs,
    // PostgreSQL compiles a statement to machine code when its estimated, not its real, cost passes a threshold. Product
    // statements are short, so compiling costs more than it saves: over a handful of rows, the Operate database suite
    // took 33 to 59 s with it and 5 s without (hosted, PostgreSQL 18.4, 2026-12-27).
    options: "-c jit=off",
  });
  // pg-pool re-emits an idle connection's error on the pool after it has discarded that client, and an
  // unhandled 'error' event is an uncaught exception: a database restart, failover or forced drop would end
  // the process. The next query opens a fresh connection, and the holder of a checked-out client is told of its
  // error (`withDedicatedSession`), so this event has nothing left to recover.
  pool.on("error", () => undefined);
  return createPostgresqlRuntimeWithPool({
    connect: async () => {
      const client = await pool.connect();
      return {
        query: async (text, values, name) => await (name === undefined ? client.query(text, values) : client.query({ name, text, ...(values === undefined ? {} : { values }) })),
        release: (error) => { client.release(error); },
        on: (event, listener) => client.on(event, listener),
        off: (event, listener) => client.off(event, listener),
      };
    },
    end: async () => { await pool.end(); },
  }, options);
}

class PoolBackedPostgresqlRuntime implements PostgresqlRuntime {
  readonly #pool: PostgresqlPoolLike;
  /** The names of the statements whose plans are kept, by their texts; `null` where none are. */
  readonly #names: Map<string, string> | null;
  /** `null` where nobody is kept from taking any connection. */
  readonly #places: ConnectionPlaces | null;
  #closePromise: Promise<void> | null = null;

  constructor(pool: PostgresqlPoolLike, names: Map<string, string> | null, places: ConnectionPlaces | null) {
    this.#pool = pool;
    this.#names = names;
    this.#places = places;
  }

  #nameOf({ text, plannedAnew }: PostgresqlQuery): string | undefined {
    if (this.#names === null || plannedAnew === true || !isOnePlannedStatement.test(text)) return undefined;
    const known = this.#names.get(text);
    if (known !== undefined || this.#names.size >= mostKeptPlans) return known;
    const name = `kept-${String(this.#names.size + 1)}`;
    this.#names.set(text, name);
    return name;
  }

  async query<Row extends PostgresqlRow = PostgresqlRow>(
    query: PostgresqlQuery,
  ): Promise<PostgresqlQueryResult<Row>> {
    // The pool's own query throws the connection away with every statement that PostgreSQL refuses, and whoever looks for damaged entries meets
    // hundreds of refusals: 811 took 6 seconds, each on a new connection (hosted, PostgreSQL 18.4, 2027-01-01).
    return await this.withDedicatedSession(async (session) => await session.query<Row>(query));
  }

  async transaction<Result>(
    run: (session: PostgresqlSession) => Promise<Result>,
  ): Promise<Result> {
    return await this.withDedicatedSession(async (session) => {
      await session.query({ text: "BEGIN ISOLATION LEVEL READ COMMITTED" });
      try {
        const result = await run(session);
        await session.query({ text: "COMMIT" });
        return result;
      } catch (error: unknown) {
        try {
          await session.query({ text: "ROLLBACK" });
        } catch (rollbackError: unknown) {
          // The connection was cut or gave no answer. PostgreSQL rolled the transaction back, unless the cut came during COMMIT: whether that
          // was done is not known then, and the caller has to find out from what is stored.
          if (rollbackError === error) throw error;
          throw new AggregateError(
            [error, rollbackError],
            "PostgreSQL transaction and rollback both failed",
          );
        }
        throw error;
      }
    });
  }

  async withDedicatedSession<Result>(
    run: (session: PostgresqlSession) => Promise<Result>,
  ): Promise<Result> {
    const connect = async () => await this.#pool.connect();
    if (this.#places === null) return await this.#within(await connect(), run);
    return await this.#places.within(connect, (client) => { client.release(); }, async (client) => await this.#within(client, run));
  }

  async #within<Result>(client: PoolClientLike, run: (session: PostgresqlSession) => Promise<Result>): Promise<Result> {
    // PostgreSQL may cut the connection while its holder computes and no query is under way. The driver then emits the error
    // on the client, to which the pool does not listen while it is checked out, and an error nobody listens to ends the
    // process. Its first word is the cause, as that the transaction was idle for too long; later queries only say that it is gone.
    // A query without an answer, as after the driver's own time limit, counts as a cut too: the next one would wait behind it.
    let cut: Error | null = null;
    const onCut = (error: Error): void => { cut ??= error; };
    client.on("error", onCut);
    try {
      return await run({
        query: async <Row extends PostgresqlRow = PostgresqlRow>(
          query: PostgresqlQuery,
        ): Promise<PostgresqlQueryResult<Row>> => {
          if (cut !== null) throw cut;
          try {
            return await executeQuery<Row>(client, query, this.#nameOf(query));
          } catch (error: unknown) {
            if (!isConnectionKept(error)) cut ??= error instanceof Error ? error : new Error("PostgreSQL query failed", { cause: error });
            throw error;
          }
        },
      });
    } finally {
      client.release(cut ?? undefined);
      client.off("error", onCut);
    }
  }

  async databaseClockEpochMs(): Promise<number> {
    const result = await this.query<
      PostgresqlRow & Readonly<{ epoch_ms: string | number }>
    >({
      text: "SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint AS epoch_ms",
    });
    const rawEpochMs = result.rows[0]?.epoch_ms;
    const epochMs =
      typeof rawEpochMs === "string" && /^(?:0|[1-9][0-9]*)$/u.test(rawEpochMs)
        ? Number(rawEpochMs)
        : rawEpochMs;
    if (typeof epochMs !== "number" || !Number.isSafeInteger(epochMs)) {
      throw new Error("PostgreSQL database clock did not return a safe epoch millisecond");
    }
    return epochMs;
  }

  async close(): Promise<void> {
    this.#closePromise ??= this.#pool.end();
    await this.#closePromise;
  }
}

/** Whether `error` tells that a statement took longer than its limit: PostgreSQL ended it, or the driver waited no longer, whichever came first. */
export function tookTooLong(error: unknown): boolean {
  return sqlStateOf(error) === "57014" || (error instanceof Error && error.message === "Query read timeout");
}

/** The code with which PostgreSQL answered, `null` for an error of the driver or the network. Each such code has a digit, which no name of a system error with five letters has. */
export function sqlStateOf(error: unknown): string | null {
  const code = error instanceof Error && "code" in error ? error.code : null;
  return typeof code === "string" && /^(?=.*[0-9])[0-9A-Z]{5}$/u.test(code) ? code : null;
}

/**
 * Whether PostgreSQL only refused the statement. Without its answer, or where it ends the connection with it (57P, 25P03, 25P04), the next one
 * would fail as well. So would every change on a connection to a server that is read-only (25006), as the old one is after a switch to another,
 * and every use of a plan that the connection keeps from before its table got other columns (0A000).
 */
function isConnectionKept(error: unknown): boolean {
  const state = sqlStateOf(error);
  return state !== null && !/^(?:08|57P|25P0[34]|25006|0A000)/u.test(state);
}

/** What PostgreSQL plans, and by itself: under a name it takes no second statement behind the first. */
const isOnePlannedStatement = /^\s*(?:SELECT|WITH|INSERT|UPDATE|DELETE)\b[^;]*$/u;

async function executeQuery<Row extends PostgresqlRow>(
  executor: Pick<PoolClientLike, "query">,
  query: PostgresqlQuery,
  name: string | undefined,
): Promise<PostgresqlQueryResult<Row>> {
  const result = await executor.query(query.text, [...(query.values ?? [])], name);
  return {
    rows: result.rows as readonly Row[],
    rowCount: result.rowCount,
  };
}

function validateOptions(options: PostgresqlRuntimeOptions): void {
  validateNonemptyString(options, "connectionString");
  validateNonemptyString(options, "applicationName");
  validateBoundedInteger(options, "maxConnections", 64);
  validateBoundedInteger(options, "connectionTimeoutMs", 2_147_483_647);
  validateBoundedInteger(options, "idleTimeoutMs", 2_147_483_647);
  validateBoundedInteger(options, "queryTimeoutMs", 2_147_483_647);
  validateBoundedInteger(options, "statementTimeoutMs", 2_147_483_647);
  validateBoundedInteger(options, "lockTimeoutMs", 2_147_483_647);
  validateBoundedInteger(
    options,
    "idleInTransactionSessionTimeoutMs",
    2_147_483_647,
  );
  const { maxConnections, readingPlaces } = options;
  if (readingPlaces === undefined) return;
  const { looks, sharedReadings } = readingPlaces;
  if (![looks, sharedReadings].every((places) => Number.isInteger(places) && places >= 1) || looks + sharedReadings >= maxConnections) {
    throw new InvalidPostgresqlRuntimeOptionsError("readingPlaces", "must each be a positive integer, and together leave connections to actions");
  }
}

function validateNonemptyString(
  options: PostgresqlRuntimeOptions,
  option: "connectionString" | "applicationName",
): void {
  if (options[option].trim() === "") {
    throw new InvalidPostgresqlRuntimeOptionsError(option, "must not be empty");
  }
}

function validateBoundedInteger(
  options: PostgresqlRuntimeOptions,
  option: Exclude<keyof PostgresqlRuntimeOptions, "connectionString" | "applicationName" | "keepsPlans" | "readingPlaces">,
  maximum: number,
): void {
  const value = options[option];
  if (!Number.isInteger(value) || value < 1 || value > maximum) {
    throw new InvalidPostgresqlRuntimeOptionsError(
      option,
      `must be an integer from 1 through ${maximum}`,
    );
  }
}
