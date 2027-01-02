/**
 * How the server's list of Workflows is asked for those on one Task Queue. Server 1.31.2 matches a name exactly only while it holds
 * none of a few characters, and otherwise lists nothing instead of refusing: it writes `"`, `\` and control characters into its SQL with a
 * backslash (`escapeCharMap`, `common/persistence/visibility/store/sql/query_converter.go`), which SQLite and PostgreSQL take for a
 * character of the name, and cuts a `'` off either end for every store (`ParseValue`, `common/sqlquery/query.go`). PostgreSQL's plugin
 * takes a `?` for a parameter besides (`Rebind`, `sqlplugin/postgresql/visibility.go`).
 */
const exactlyAsked = /^[^"'\\?\p{Cc}]*/u;

/** Whether every row of an answer to `onTaskQueue` is on `taskQueue`, so that one of them tells that there is one. */
export const isAskedExactly = (taskQueue: string): boolean => exactlyAsked.exec(taskQueue)?.[0] === taskQueue;

/**
 * The conditions that hold for every Workflow on `taskQueue` and, where its name cannot be asked for, for others too: each row tells its own
 * Task Queue, which every caller compares.
 */
export function onTaskQueue(taskQueue: string, ...conditions: readonly string[]): string {
  const [asked = ""] = exactlyAsked.exec(taskQueue) ?? [];
  const named = isAskedExactly(taskQueue) ? [`TaskQueue = "${taskQueue}"`] : asked === "" ? [] : [`TaskQueue STARTS_WITH "${asked}"`];
  return [...named, ...conditions].reduce((all, one) => all === "" ? one : `${all} AND ${one}`, "");
}
