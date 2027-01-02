/** Finds the statements of the shipped sources that write rows of the shared database, so that a test can hold who writes what. */
import { readdirSync, readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

export type Writer = Readonly<{
  /** The file below `platform`, without its `src`, and the function or method with the statement. */
  place: string;
  kind: "INSERT" | "UPDATE";
  /** The table without its schema. Where the statement is given its table, what it has in its place. */
  table: string;
  text: string;
}>;

const platform = new URL("../../../../", import.meta.url);

type Source = Readonly<{ path: string; text: string }>;

/** The TypeScript files that the packages of the platform ship. */
export function shippedSources(): readonly Source[] {
  return ["apps", "foundation", "modules"].flatMap((layer) => {
    const packages = new URL(`${layer}/`, platform);
    return readdirSync(packages, { withFileTypes: true }).filter((each) => each.isDirectory()).flatMap(({ name }) => {
      const sources = new URL(`${name}/src/`, packages);
      let files: readonly string[];
      try {
        files = readdirSync(fileURLToPath(sources), { recursive: true, encoding: "utf8" });
      } catch {
        return [];
      }
      return files.filter((file) => /\.tsx?$/u.test(file)).map((file) => ({ path: `${layer}/${name}/${file}`, text: readFileSync(new URL(file, sources), "utf8") }));
    });
  });
}

/** The migrations of all modules, in their order. */
export function migrations(): string {
  const found = ["foundation", "modules"].flatMap((layer) => readdirSync(fileURLToPath(new URL(`${layer}/`, platform)), { recursive: true, encoding: "utf8" })
    .filter((file) => /\/migrations\/[^/]+\.sql$/u.test(file) && !file.includes("node_modules"))
    .map((file) => ({ name: file.slice(file.lastIndexOf("/") + 1), url: new URL(`${layer}/${file}`, platform) })));
  return found.toSorted((left, right) => left.name < right.name ? -1 : 1).map(({ url }) => readFileSync(url, "utf8")).join("\n");
}

const constants = (text: string): ReadonlyMap<string, string> =>
  new Map([...text.matchAll(/\bconst (\w+)(?:: string)? = (["`])([^]*?)\2/gu)].map(([, name = "", , value = ""]) => [name, value]));

const statement = /\b(INSERT\s+INTO|MERGE\s+INTO|COPY|(?<!\bFOR\s+(?:NO\s+KEY\s+)?)(?<!\bDO\s+)UPDATE)\s+(?:ONLY\s+)?(?:bpmn_platform\.(\w+)|(\$\{[\w.]+\}))/giu;
/** The head of a function or a method, as all sources are indented alike. */
const head = /^(?:(?:export )?(?:async )?function (\w+)|(?:export )?const (\w+) = (?:async )?[(<]|  (?:(?:private|public|static) )*(?:async )?(#?(?!(?:if|for|while|switch|return|catch)\b)\w+)(?:<[^>]*>)?\()/gmu;

/** Every statement of `sources` that makes or changes rows. A name that a file shares with others is looked for in the file first. */
export function writersIn(sources: readonly Source[]): readonly Writer[] {
  const shared = new Map(sources.flatMap(({ text }) => [...constants(text)].filter(([name]) => new RegExp(String.raw`\bexport const ${name}\b`, "u").test(text))));
  return sources.flatMap(({ path, text }) => {
    const own = constants(text);
    const heads = [...text.matchAll(head)];
    return [...text.matchAll(statement)].map(({ 0: words, 1: verb = "", 2: literal, 3: given = "", index }) => {
      const named = literal ?? /^bpmn_platform\.(\w+)$/u.exec(own.get(given.slice(2, -1)) ?? shared.get(given.slice(2, -1)) ?? "")?.[1];
      const [, ...names] = heads.findLast((each) => each.index < index) ?? [];
      const rest = text.slice(index, index + words.length + 2_000);
      return {
        place: `${path} ${names.find((name) => name !== undefined) ?? "?"}`, kind: /^UPDATE/iu.test(verb) ? "UPDATE" as const : "INSERT" as const,
        table: named ?? given, text: rest.slice(0, rest.search(/`|",/u)),
      };
    });
  });
}
