/**
 * TypeScript halves of one writer per effect (guard 17) and field liveness (guard 19) of
 * docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation; `scripts/kernel-effects.lean` and
 * `scripts/kernel-liveness.lean` are the Lean halves.
 * Also the hook-defaults guard of KD7 (docs/REWRITE-2-PROPOSAL.md), in both languages.
 *
 * Dispatch guards see matches and miss effects: nine completers passed guards 1 and 2. So this scan reads who calls the
 * effect primitives, and which state fields a spread update writes, the summarized fields of DC29 (one writer owner
 * each) included. Liveness is by field name, which is coarser than the Lean scan's per-structure reading, because a
 * TypeScript property name is shared across interfaces.
 */
import {
  closeOf,
  emptyInputFinding,
  finding,
  isJustified,
  leanDeclarations,
  TokenKind,
  typeScriptEnums,
  type KernelTree,
  type Source,
  type Token,
} from "./kernel-guard-scan.ts";

const kernelPrefix = "packages/kernel/src/";

/** An effect primitive and the modules that may call it (`state` always may, because it defines them). */
type CallRule = Readonly<{ name: string; callers: readonly string[]; label: string }>;

/** KD5: the modules that spell a called instance's identifier, as `spellers` in scripts/kernel-effects.lean, State included. */
const spellers = ["state", "step/commit", "publish", "host", "run", "population", "hooks", "step/inputs", "feature/correlation"];
const spelling = "a called instance's identifier is spelled only at commit, in publication and by readers of committed names";
/** KD5: a body reads a pending activation's number only through `hooks`' prospective identifier, as `prospective` in scripts/kernel-effects.lean. */
const prospective = "a pending activation's number is read only by the Call's identity bound and the receiver order";

const callRules: readonly CallRule[] = [
  { name: "emit", callers: ["feature/flow"], label: "flow tokens are emitted only by Flow" },
  { name: "deferBegins", callers: ["feature/multi-instance"], label: "deferred begins are stacked only by MultiInstance" },
  // Data writes through `setVariableAs`, which State's own `setVariable` and `setUnoffered` serve, so a State call is what
  // keeps their rules from reading nothing, as `activate`'s below.
  { name: "setVariableAs", callers: ["feature/data"], label: "variables are written only by Data" },
  { name: "setVariable", callers: ["feature/data", "state"], label: "variables are written only by Data" },
  { name: "setUnoffered", callers: ["feature/data", "state"], label: "variables are written only by Data" },
  { name: "beginOccurrence", callers: ["step"], label: "occurrences are created only by Step and State" },
  { name: "startReserved", callers: ["step"], label: "occurrences are created only by Step and State" },
  { name: "reserve", callers: ["step"], label: "occurrences are created only by Step and State" },
  { name: "removeOccurrence", callers: ["step"], label: "occurrences are removed only by Step and State" },
  { name: "cancelOccurrence", callers: ["step"], label: "occurrences are removed only by Step and State" },
  // `Kernel.State.activate` lists State among its callers too (scripts/kernel-effects.lean): only State's own
  // `reserve` and `beginOccurrence` count activations, so a State call is what keeps the rule from reading nothing.
  { name: "activate", callers: ["step", "state"], label: "activations are counted only by Step and State" },
  ...["instanceTextWith", "instanceText", "calledInstanceId"].map((name) => ({ name, callers: spellers, label: spelling })),
  { name: "ctxProvisional", callers: ["hooks"], label: prospective },
  { name: "ctxNameText", callers: ["hooks", "feature/propagation/throws"], label: prospective },
  { name: "ctxNameFits", callers: ["feature/work/call"], label: prospective },
];

/** The completion and begin pipelines, the join offer, idle completion and the lifecycle notifications: only the Step
 * family (`pipelineCallers` in scripts/kernel-effects.lean) calls these hooks, named, not a prefix. */
const pipelineCallers = new Set(["step", "step/begin", "step/offer"]);
const pipelineHooks = new Set(["leave", "writeOutputs", "completed", "outflow", "instanceCompleted", "instanceEnded",
  "handlerCompleted", "handlerEnded", "completeScope", "completeCall", "completeBody", "cancelled", "written",
  "arriveStart", "startValues", "enterActivity", "behaveActivity", "enterBody", "behaveBody", "enterSubProcess",
  "behaveSubProcess", "enterEvent", "openCatch", "behaveCatch", "arriveThrow", "arriveLink", "opensArms", "openBegun",
  "openTimers", "evaluateBegun", "evaluateTaken", "openRoot", "listen", "take", "arriveGateway"]);

const stateFieldWriters: Readonly<Record<string, readonly string[]>> = {
  activations: ["state", "step"],
  variables: ["state"],
  writes: ["state", "step"],
  draft: ["state", "step", "hooks"],
};

/**
 * The records a spread update is read for the summarized fields (DC29), by the spread source's last name (`...state`,
 * `...state.slots`, `...current.slots.compensation`): the content fields a DC21 or DC29 index summarizes, as
 * `summarizedFields` in scripts/kernel-effects.lean names them, and the fields holding the next record down, which an
 * update replaces field by field only by a spread of that record. Each summarized field has one writer owner, the State
 * layer with `step`, whose primitives keep its index (`state/summarized.ts` for the ones features change).
 */
type SummarizedRecord = Readonly<{ label: string; fields: readonly string[]; holds: Readonly<Record<string, string>> }>;
const summarizedRecords: Readonly<Record<string, SummarizedRecord>> = {
  state: { label: "State", fields: ["queuedTokens", "batchTokens", "openItems", "occurrences", "scopes", "transitions"], holds: { slots: "slots" } },
  slots: { label: "FeatureSlots", fields: ["parked", "held"], holds: { compensation: "compensation" } },
  compensation: { label: "Compensations", fields: ["runs"], holds: {} },
};
const summarizedOwners = ["state", "step"];

/** The summarized fields at and below a field holding the record `held`. */
function summarizedBelow(held: string): string[] {
  const record = summarizedRecords[held];
  if (record === undefined) return [];
  return [...record.fields.map((field) => `${record.label}.${field}`), ...Object.values(record.holds).flatMap(summarizedBelow)];
}

/** A field an object literal sets: its name, line, whether it is shorthand, and whether its value spreads a record. */
type SetField = Readonly<{ name: string; line: number; shorthand: boolean; spreads: boolean }>;

/** The records by the type a binding is annotated with (`next: State`), as `summarizedRecords` names them. */
const recordTypes: Readonly<Record<string, string>> = { State: "state", FeatureSlots: "slots", Compensations: "compensation" };

/** The plain path (`state`, `state.slots`) starting at `from`: its names, and the index after it. */
function pathAt(tokens: readonly Token[], from: number): Readonly<{ names: string[]; next: number }> {
  const names: string[] = [];
  let next = from;
  while (tokens[next]?.kind === TokenKind.Word) {
    names.push(tokens[next]?.text ?? "");
    if (tokens[next + 1]?.text === "." && tokens[next + 2]?.kind === TokenKind.Word) next += 2;
    else break;
  }
  return { names, next: names.length === 0 ? from : next + 1 };
}

/**
 * The names a module binds to a ruled record, each with the record: the record's own field name (`state`, `slots`,
 * `compensation`), a binding annotated with its type (`next: State`), and a binding of another such name or path
 * (`const s = state`, `const held = next.slots`), so a spread under another name is still read.
 */
export function recordAliases(tokens: readonly Token[]): Map<string, string> {
  const aliases = new Map<string, string>(Object.keys(summarizedRecords).map((name) => [name, name]));
  for (let i = 0; i + 2 < tokens.length; i += 1) {
    const record = recordTypes[tokens[i + 2]?.text ?? ""];
    if (record !== undefined && tokens[i]?.kind === TokenKind.Word && tokens[i + 1]?.text === ":" && tokens[i + 3]?.text !== ".") {
      aliases.set(tokens[i]?.text ?? "", record);
    }
  }
  for (let changed = true; changed;) {
    changed = false;
    for (let i = 0; i + 3 < tokens.length; i += 1) {
      if (!["const", "let", "var"].includes(tokens[i]?.text ?? "") || tokens[i + 2]?.text !== "=") continue;
      const name = tokens[i + 1]?.text ?? "";
      const { names, next } = pathAt(tokens, i + 3);
      const resolved = resolveRecord(aliases, names);
      const ends = tokens[next] === undefined || tokens[next]?.text === ";" || tokens[next]?.text === "," ||
        tokens[next]?.line !== tokens[next - 1]?.line;
      if (resolved !== undefined && ends && !aliases.has(name)) {
        aliases.set(name, resolved);
        changed = true;
      }
    }
  }
  return aliases;
}

/** The record a plain path names: its last name's record when that is a field holding one, else its alias. */
function resolveRecord(aliases: ReadonlyMap<string, string>, names: readonly string[]): string | undefined {
  const last = names.at(-1);
  if (last === undefined) return undefined;
  if (names.length > 1) return summarizedRecords[last] === undefined ? undefined : last;
  return aliases.get(last);
}

/** The fields an object literal sets at its own depth, from `next` up to its closing brace. */
function literalFields(tokens: readonly Token[], next: number): SetField[] {
  const fields: SetField[] = [];
  let depth = 0;
  for (let k = next; k < tokens.length; k += 1) {
    const text = tokens[k]?.text ?? "";
    if (tokens[k]?.kind === TokenKind.Punct && (text === "{" || text === "(" || text === "[")) depth += 1;
    if (tokens[k]?.kind === TokenKind.Punct && (text === "}" || text === ")" || text === "]")) {
      if (depth === 0) break;
      depth -= 1;
    }
    if (depth !== 0 || tokens[k]?.kind !== TokenKind.Word) continue;
    const after = tokens[k + 1]?.text;
    const shorthand = (tokens[k - 1]?.text === "," || tokens[k - 1]?.text === "{") && (after === "," || after === "}");
    if (after === ":" || shorthand) {
      fields.push({ name: text, line: tokens[k]?.line ?? 0, shorthand, spreads: !shorthand && tokens[k + 2]?.text === "{" && tokens[k + 3]?.text === "..." });
    }
  }
  return fields;
}

/** A record update: the record it copies (`null` when no ruled record), whether that is the State itself, and the fields it sets. */
type RecordUpdate = Readonly<{ record: string | undefined; whole: boolean; fields: SetField[] }>;

/**
 * The spread at `start` (a `...` token) of a plain source path (`state`, `state.slots`, an alias of either) and the
 * fields its object literal sets beside it, up to the closing brace; `null` for a spread of any other expression, such
 * as a call.
 */
function spreadUpdate(tokens: readonly Token[], start: number, aliases: ReadonlyMap<string, string>): RecordUpdate | null {
  const { names, next } = pathAt(tokens, start + 1);
  if (names.length === 0 || (tokens[next]?.text !== "," && tokens[next]?.text !== "}")) return null;
  return { record: resolveRecord(aliases, names), whole: names.length === 1, fields: literalFields(tokens, next) };
}

/**
 * `Object.assign(target, ...sources)` at `start` (the `Object` token) where a source is a ruled record by a plain path:
 * the fields its object-literal arguments set, read as a spread update of that record.
 */
function assignUpdate(tokens: readonly Token[], start: number, aliases: ReadonlyMap<string, string>): RecordUpdate | null {
  if (tokens[start + 1]?.text !== "." || tokens[start + 2]?.text !== "assign" || tokens[start + 3]?.text !== "(") return null;
  const close = closeOf(tokens, start + 3);
  const fields: SetField[] = [];
  let record: string | undefined;
  let whole = false;
  for (let k = start + 4; k < close - 1; k += 1) {
    if (tokens[k]?.text === "{") {
      fields.push(...literalFields(tokens, k + 1));
      k = closeOf(tokens, k) - 1;
      continue;
    }
    if (tokens[k]?.text === "(" || tokens[k]?.text === "[") {
      k = closeOf(tokens, k) - 1;
      continue;
    }
    const startsArgument = tokens[k - 1]?.text === "(" || tokens[k - 1]?.text === ",";
    if (!startsArgument || tokens[k]?.kind !== TokenKind.Word) continue;
    const { names, next } = pathAt(tokens, k);
    const resolved = resolveRecord(aliases, names);
    if (resolved !== undefined && (tokens[next]?.text === "," || tokens[next]?.text === ")")) {
      record ??= resolved;
      whole ||= names.length === 1 && resolved === "state";
    }
  }
  return record === undefined ? null : { record, whole, fields };
}

function moduleOf(source: Source): string {
  return source.file.slice(kernelPrefix.length).replace(/\.ts$/u, "");
}

/** Whether `module` is `writer` or one of its sub-modules, as the Lean rule's name prefix reads it (`allowedFor`). */
function within(module: string, writer: string): boolean {
  return module === writer || module.startsWith(`${writer}/`);
}

/** Guard 17: each effect primitive is called only from its writer, and `State`'s effect fields are spread-updated only there. */
export function effectWriterFindings(tree: KernelTree): string[] {
  if (tree.typeScript.length === 0) return [emptyInputFinding(17, "TypeScript kernel modules")];
  const findings: string[] = [];
  const declared = new Set<string>();
  const called = new Set<string>();
  let ownerWritesSummarized = false;
  for (const source of tree.typeScript) {
    const module = moduleOf(source);
    const { tokens } = source;
    const aliases = recordAliases(tokens);
    for (let i = 0; i < tokens.length; i += 1) {
      const token = tokens[i];
      if (token === undefined) continue;
      const isCall = tokens[i + 1]?.text === "(" && tokens[i - 1]?.text !== ".";
      if (within(module, "state") && tokens[i - 1]?.text === "function") declared.add(token.text);
      const rule = callRules.find((candidate) => candidate.name === token.text);
      if (rule !== undefined && isCall && tokens[i - 1]?.text !== "function") {
        if (rule.callers.some((writer) => within(module, writer))) called.add(rule.name);
        else if (!within(module, "state") && !isJustified(source, token.line, 17)) {
          findings.push(finding(17, source, token.line, `${rule.name} called outside its writer (${rule.label})`));
        }
      }
      if (token.text === "hooks" && tokens[i + 1]?.text === "." && tokens[i + 3]?.text === "(" && pipelineHooks.has(tokens[i + 2]?.text ?? "") &&
        !pipelineCallers.has(module) && !isJustified(source, token.line, 17)) {
        findings.push(finding(17, source, token.line, `pipeline hook ${tokens[i + 2]?.text} called outside Step's one pipeline`));
      }
      const update = token.text === "..." ? spreadUpdate(tokens, i, aliases)
        : token.text === "Object" ? assignUpdate(tokens, i, aliases) : null;
      if (update !== null) {
        const record = update.record === undefined ? undefined : summarizedRecords[update.record];
        const owner = summarizedOwners.some((writer) => within(module, writer));
        for (const field of update.fields) {
          const allowed = update.record === "state" && update.whole ? stateFieldWriters[field.name] : undefined;
          if (allowed !== undefined && !field.shorthand && !allowed.some((writer) => within(module, writer)) && !isJustified(source, field.line, 17)) {
            findings.push(finding(17, source, field.line, `spread update writes State.${field.name} outside ${allowed.join(" and ")}`));
          }
          if (record === undefined) continue;
          const held = record.holds[field.name];
          const written = record.fields.includes(field.name) ? [`${record.label}.${field.name}`]
            : held !== undefined && !field.spreads ? summarizedBelow(held) : [];
          if (written.length === 0) continue;
          if (owner) ownerWritesSummarized = true;
          else if (!isJustified(source, field.line, 17)) {
            findings.push(finding(17, source, field.line,
              `spread update writes ${written.join(", ")}, a summarized field, outside its owner, state and step`));
          }
        }
      }
    }
  }
  for (const rule of callRules) {
    if (declared.has(rule.name) && !called.has(rule.name)) findings.push(`G17: ${rule.name} is declared but no allowed writer calls it, so the rule read nothing`);
  }
  if (declared.size === 0 || !callRules.some((rule) => declared.has(rule.name))) findings.push(emptyInputFinding(17, "effect primitives in state.ts"));
  if (!ownerWritesSummarized) findings.push("G17: no State or step module writes a summarized field, so the summarized-field rule read nothing");
  return findings;
}

/**
 * Variants no module builds until their producer is built (guard 17), as `unbuiltConstructors` in
 * scripts/kernel-effects.lean: only the module defining the tag may write `tag: <Enum>.<Member>`, which its union type does.
 */
const unbuiltVariants = [
  { enumName: "TokenTag", member: "Deferred", home: "state/token", label: "deferred actions are queued by none until one is built (R-15)" },
] as const;

/** Guard 17's unbuilt variants: a `tag: <Enum>.<Member>` outside the defining module builds one; a missing member fails. */
export function unbuiltVariantFindings(tree: KernelTree): string[] {
  const enums = typeScriptEnums(tree.typeScript);
  const findings: string[] = [];
  for (const variant of unbuiltVariants) {
    if (enums.get(variant.enumName)?.members.has(variant.member) !== true) {
      findings.push(`G17: ${variant.enumName}.${variant.member} is not declared, so its rule read nothing`);
      continue;
    }
    for (const source of tree.typeScript) {
      if (within(moduleOf(source), variant.home)) continue;
      const { tokens } = source;
      for (let i = 2; i < tokens.length; i += 1) {
        const builds = tokens[i - 2]?.text === "tag" && tokens[i - 1]?.text === ":" && tokens[i]?.text === variant.enumName &&
          tokens[i + 1]?.text === "." && tokens[i + 2]?.text === variant.member;
        if (builds && !isJustified(source, tokens[i]?.line ?? 0, 17)) {
          findings.push(finding(17, source, tokens[i]?.line ?? 0, `builds ${variant.enumName}.${variant.member} (${variant.label})`));
        }
      }
    }
  }
  return findings;
}

/** `il/types.ts` and the submodules it re-exports. */
function isIlTypes(file: string): boolean {
  return file === `${kernelPrefix}il/types.ts` || file.startsWith(`${kernelPrefix}il/types/`);
}

function isCodec(file: string): boolean {
  return file.startsWith(`${kernelPrefix}il/codec`);
}

/** Field names of the interfaces in `il/types.ts`, with the line each is declared on. */
export function ilFieldNames(source: Source): Map<string, number> {
  const { tokens } = source;
  const fields = new Map<string, number>();
  for (let i = 0; i < tokens.length; i += 1) {
    if (tokens[i]?.text !== "interface") continue;
    let open = i + 2;
    while (open < tokens.length && tokens[open]?.text !== "{") open += 1;
    const close = closeOf(tokens, open);
    let depth = 0;
    for (let k = open + 1; k < close - 1; k += 1) {
      const text = tokens[k]?.text ?? "";
      if (tokens[k]?.kind === TokenKind.Punct && (text === "{" || text === "(" || text === "[" || text === "<")) depth += 1;
      if (tokens[k]?.kind === TokenKind.Punct && (text === "}" || text === ")" || text === "]" || text === ">")) depth -= 1;
      const atFieldStart = depth === 0 && tokens[k]?.kind === TokenKind.Word && tokens[k + 1]?.text === ":" &&
        (tokens[k - 1]?.text === "readonly" || tokens[k - 1]?.text === ";" || tokens[k - 1]?.text === "{" || k === open + 1);
      if (atFieldStart) fields.set(text, tokens[k]?.line ?? 0);
    }
  }
  return fields;
}

/**
 * Guard 19: every IL field is read by a non-codec module (an admission refusal reads it too). A helper in the IL type
 * modules reads a field as the Lean half counts a `Kernel.IL.Types` function, but there only a member access counts:
 * the declarations `readonly x:` and `{ x:` share the shorthand and destructuring tokens.
 */
export function fieldLivenessFindings(tree: KernelTree): string[] {
  const ilFiles = tree.typeScript.filter((source) => isIlTypes(source.file));
  if (!ilFiles.some((source) => source.file === `${kernelPrefix}il/types.ts`)) return [emptyInputFinding(19, "packages/kernel/src/il/types.ts")];
  const fields = ilFiles.flatMap((il) => [...ilFieldNames(il)].map(([field, line]) => [field, il, line] as const));
  if (fields.length === 0) return [emptyInputFinding(19, "IL interface fields")];
  const readers = tree.typeScript.filter((source) => !isCodec(source.file));
  const read = new Set<string>();
  for (const source of readers) {
    const { tokens } = source;
    const declares = isIlTypes(source.file);
    for (let i = 0; i < tokens.length; i += 1) {
      const token = tokens[i];
      if (token === undefined || token.kind !== TokenKind.Word) continue;
      if (tokens[i - 1]?.text === "." || tokens[i - 1]?.text === "?.") read.add(token.text);
      if (!declares && (tokens[i - 1]?.text === "{" || tokens[i - 1]?.text === ",")) {
        const next = tokens[i + 1]?.text;
        if (next === "," || next === "}" || next === ":") read.add(token.text);
      }
    }
  }
  return fields.flatMap(([field, il, line]) => read.has(field) || isJustified(il, line, 19)
    ? []
    : [finding(19, il, line, `IL field ${field} is read by no non-codec module and refused by no admission module`)]);
}

type Field = Readonly<{ name: string; line: number; value: readonly Token[] }>;

/**
 * The fields of the record the bracket at `open` opens: each name at depth one that starts a line or follows `{` or `,`
 * and is followed by `separator` (`:` in a TypeScript object, `:=` in a Lean structure instance), with its value's tokens.
 */
function recordFields(tokens: readonly Token[], open: number, separator: string): Field[] {
  const close = closeOf(tokens, open);
  const starts: number[] = [];
  let depth = 0;
  for (let k = open + 1; k < close - 1; k += 1) {
    const token = tokens[k];
    if (token === undefined) break;
    const previous = tokens[k - 1];
    const leads = previous?.text === "{" || previous?.text === "," || previous?.line !== token.line;
    if (depth === 0 && token.kind === TokenKind.Word && tokens[k + 1]?.text === separator && leads) starts.push(k);
    if (token.kind === TokenKind.Punct && ["(", "[", "{", "⟨"].includes(token.text)) depth += 1;
    if (token.kind === TokenKind.Punct && [")", "]", "}", "⟩"].includes(token.text)) depth -= 1;
  }
  return starts.map((start, index) => ({
    name: tokens[start]?.text ?? "",
    line: tokens[start]?.line ?? 0,
    value: tokens.slice(start + 2, starts[index + 1] ?? close - 1),
  }));
}

/** The fields of the Lean `structure <name> where` block: each name in the field column followed by `:`, with its
 * type and default value; `null` when `source` declares no such structure. */
export function leanStructureFields(source: Source, name: string): Field[] | null {
  const declaration = leanDeclarations(source.tokens).find((candidate) => candidate.kind === "structure" && candidate.name === name);
  if (declaration === undefined) return null;
  const tokens = source.tokens.slice(declaration.tokenStart, declaration.tokenEnd);
  const column = tokens.find((token, index) => index > 0 && token.line > (tokens[0]?.line ?? 0))?.column;
  const starts = tokens.flatMap((token, index) =>
    token.column === column && token.kind === TokenKind.Word && tokens[index + 1]?.text === ":" ? [index] : []);
  return starts.map((start, index) => ({
    name: tokens[start]?.text ?? "",
    line: tokens[start]?.line ?? 0,
    value: tokens.slice(start + 2, starts[index + 1] ?? tokens.length),
  }));
}

/** The record a declaration binds: the first `{` after `binder` in `source`, read as a record literal. */
function boundRecord(source: Source, binder: (tokens: readonly Token[], index: number) => boolean, separator: string): Field[] | null {
  const { tokens } = source;
  const at = tokens.findIndex((_, index) => binder(tokens, index));
  if (at === -1) return null;
  const open = tokens.findIndex((token, index) => index > at && token.text === "{");
  return open === -1 ? null : recordFields(tokens, open, separator);
}

/** Whether a default fails as an unregistered mechanism: `refuse`, or the invariant failure `select`, `correlates` and
 * `delivered` return directly (`.invariant` in Lean, `SemanticCause.Invariant` in TypeScript). */
const fails = (field: Field): boolean => field.value.some((token, index, value) =>
  token.text === "refuse" || token.text === ".invariant" ||
  (token.text === "SemanticCause" && value[index + 1]?.text === "." && value[index + 2]?.text === "Invariant"));

const HookClass = { Transition: "transition or input hook", Stage: "stage", Notification: "notification", Query: "query" } as const;
type HookClass = (typeof HookClass)[keyof typeof HookClass];

type HookLanguage = "lean" | "typeScript";

/**
 * What each query answers when its feature is absent (OD2 (1), docs/REWRITE-2-PROPOSAL.md, "Hook defaults"), as the
 * token text after the default's `=>`. `select`, `correlates` and `delivered` answer an invariant error instead, because
 * a registry without them is a wiring defect, so the registry must fill them (`fails`). `construct` answers
 * `unsupported` (`mapping.structuredParameter`): a registry may build no structured value, and the reference registry
 * builds them.
 */
const invariantError: Readonly<Record<HookLanguage, RegExp>> = {
  lean: /^\.error \( \.semanticFailure \.invariant(?: |$)/u,
  typeScript: /^semanticFailure \( SemanticCause \. Invariant(?: |$)/u,
};
const absentAnswers: Readonly<Record<string, Readonly<Record<HookLanguage, RegExp>>>> = {
  catches: { lean: /^none$/u, typeScript: /^null$/u },
  eventStart: { lean: /^none$/u, typeScript: /^null$/u },
  competes: { lean: /^false$/u, typeScript: /^false$/u },
  opensArms: { lean: /^false$/u, typeScript: /^false$/u },
  startsFired: { lean: /^\.ok \[ \]$/u, typeScript: /^committed \( \[ \] \)$/u },
  evaluate: { lean: /^\.failure(?: |$)/u, typeScript: /^\( \{ tag : EvaluationTag \. Failure(?: |$)/u },
  construct: { lean: /^\.unsupported(?: |$)/u, typeScript: /^\( \{ tag : EvaluationTag \. Unsupported(?: |$)/u },
  select: invariantError,
  correlates: invariantError,
  delivered: invariantError,
};

type HookDefault = Readonly<{ name: string; line: number; tokens: readonly Token[] }>;

/**
 * The class of each Lean `Hooks` field, read from `structure Hooks` itself: a field answering `Except Failure (State × _)`
 * is a stage of a begin (R-69), which hands the next state on with what the next stage reads; any other field whose
 * result type is not `Outcome` is a query; an `Outcome` field after the `-- Notifications` section comment is a
 * notification, any earlier one a transition or input hook. Lean is the semantic authority, so the TypeScript defaults
 * take their class by field name.
 */
function leanHookClasses(source: Source): Readonly<{ classes: ReadonlyMap<string, HookClass>; defaults: readonly HookDefault[] }> | string | null {
  const fields = leanStructureFields(source, "Hooks");
  if (fields === null || fields.length === 0) return null;
  const first = fields[0]?.line ?? 0;
  const last = fields.at(-1)?.line ?? 0;
  const section = [...source.comments].find(([line, text]) => line >= first && line <= last && text.trim() === "Notifications")?.[0];
  if (section === undefined) return `${source.file}: structure Hooks has no \`-- Notifications\` section, so the classes of its fields are unknown`;
  const classes = new Map<string, HookClass>();
  const defaults: HookDefault[] = [];
  for (const field of fields) {
    const assign = field.value.findIndex((token) => token.text === ":=");
    const signature = field.value.slice(0, assign === -1 ? field.value.length : assign);
    const result = signature.slice(signature.findLastIndex((token) => token.text === "→") + 1).map((token) => token.text);
    const stage = ["Except", "Failure", "(", "State", "×"].every((text, index) => result[index] === text);
    classes.set(field.name, stage ? HookClass.Stage : result.at(-1) !== "Outcome" ? HookClass.Query
      : field.line > section ? HookClass.Notification : HookClass.Transition);
    defaults.push({ name: field.name, line: field.line, tokens: assign === -1 ? [] : field.value.slice(assign + 1) });
  }
  return { classes, defaults };
}

/** Whether each default is what its class promises: transitions and inputs refuse, stages fail as an unregistered
 * mechanism (`invariantError`, so `fails` makes the registry fill them), notifications return the state they received,
 * queries give their feature-absent answer. */
function hookClassFindings(
  label: string, file: string, language: HookLanguage, defaults: readonly HookDefault[], classes: ReadonlyMap<string, HookClass>,
): string[] {
  return defaults.flatMap(({ name, line, tokens }) => {
    const where = `${label} ${file}:${line}`;
    const hookClass = classes.get(name);
    if (hookClass === undefined) return [`${where}: ${name} is no field of Kernel/Hooks.lean's structure Hooks, so its class is unknown`];
    const arrow = tokens.findIndex((token) => token.text === "=>");
    const body = arrow === -1 ? "" : tokens.slice(arrow + 1).map((token) => token.text).join(" ");
    if (hookClass === HookClass.Transition) {
      return /^refuse(?: |$)/u.test(body) ? [] : [`${where}: ${hookClass} ${name} does not default to a refusal`];
    }
    if (hookClass === HookClass.Stage) {
      return invariantError[language].test(body) ? [] : [`${where}: ${hookClass} ${name} does not default to an invariant error`];
    }
    if (hookClass === HookClass.Notification) {
      const received = tokens.slice(0, Math.max(arrow, 0)).findLast((token) => token.kind === TokenKind.Word)?.text;
      const noOp = language === "lean" ? `.ok ${received}` : `committed ( ${received} )`;
      return received !== undefined && body === noOp ? [] : [`${where}: ${hookClass} ${name} does not default to a no-op that returns the state it received`];
    }
    const absent = absentAnswers[name];
    if (absent === undefined) return [`${where}: ${hookClass} ${name} has no declared feature-absent answer`];
    return absent[language].test(body) ? [] : [`${where}: ${hookClass} ${name} does not default to its feature-absent answer`];
  });
}

/**
 * KD7's hook defaults (OD2 (1), approved 2026-11-17): transition and input hooks default to a refusal and stages to an
 * invariant error, and the registry fills every field whose default fails, so neither runs in production; notifications
 * default to a no-op; queries default to what an absent feature answers. The classes come from `structure Hooks` (`leanHookClasses`).
 */
export function hookDefaultFindings(tree: KernelTree): string[] {
  const label = "KD7 hook defaults";
  const lean = (file: string) => tree.lean.find((source) => source.file === file);
  const typeScript = (file: string) => tree.typeScript.find((source) => source.file === file);
  const leanHooks = lean("Kernel/Hooks.lean");
  const leanRegistry = lean("Kernel/Registry.lean");
  const tsHooks = typeScript(`${kernelPrefix}hooks.ts`);
  const tsRegistry = typeScript(`${kernelPrefix}registry.ts`);
  const pairs: ReadonlyArray<Readonly<{ defaults: Field[] | null; filled: Field[] | null; registry: Source | undefined; what: string }>> = [
    {
      defaults: leanHooks === undefined ? null : leanStructureFields(leanHooks, "Hooks"),
      filled: leanRegistry === undefined ? null : boundRecord(leanRegistry,
        (tokens, index) => tokens[index]?.text === "def" && tokens[index + 1]?.text === "hooks" && tokens[index]?.column === 0, ":="),
      registry: leanRegistry,
      what: "Lean `structure Hooks` and `Registry.hooks`",
    },
    {
      defaults: tsHooks === undefined ? null : boundRecord(tsHooks,
        (tokens, index) => tokens[index]?.text === "const" && tokens[index + 1]?.text === "defaultHooks", ":"),
      filled: tsRegistry === undefined ? null : boundRecord(tsRegistry,
        (tokens, index) => tokens[index]?.text === "const" && tokens[index + 1]?.text === "hooks", ":"),
      registry: tsRegistry,
      what: "TypeScript `defaultHooks` and `registry.ts#hooks`",
    },
  ];
  const filledFindings = pairs.flatMap(({ defaults, filled, registry, what }) => {
    const failing = (defaults ?? []).filter(fails);
    if (failing.length === 0 || filled === null || registry === undefined) return [`${label}: read no ${what}, so the guard read nothing`];
    const names = new Set(filled.map((field) => field.name));
    return failing.flatMap((field) => names.has(field.name)
      ? []
      : [`${label} ${registry.file}: the registry leaves ${field.name} to its failing default, which would run in production`]);
  });
  const leanClasses = leanHooks === undefined ? null : leanHookClasses(leanHooks);
  if (leanHooks === undefined || leanClasses === null) return filledFindings;
  if (typeof leanClasses === "string") return [...filledFindings, `${label} ${leanClasses}`];
  // A TypeScript record field's value runs up to the next field, so it keeps the `,` that separates them.
  const typeScriptDefaults: readonly HookDefault[] = (pairs[1]?.defaults ?? []).map((field) =>
    ({ name: field.name, line: field.line, tokens: field.value.at(-1)?.text === "," ? field.value.slice(0, -1) : field.value }));
  return [
    ...filledFindings,
    ...hookClassFindings(label, leanHooks.file, "lean", leanClasses.defaults, leanClasses.classes),
    ...(tsHooks === undefined ? [] : hookClassFindings(label, tsHooks.file, "typeScript", typeScriptDefaults, leanClasses.classes)),
  ];
}

/** The body of each top-level `function NAME` of `source`, as token ranges `[open, close)`. */
function functionBodies(source: Source): Map<string, readonly [number, number]> {
  const bodies = new Map<string, readonly [number, number]>();
  const { tokens } = source;
  for (let i = 0; i + 1 < tokens.length; i += 1) {
    if (tokens[i]?.text !== "function" || tokens[i + 1]?.kind !== TokenKind.Word) continue;
    let open = closeOf(tokens, i + 2);
    while (open < tokens.length && tokens[open]?.text !== "{") open += 1;
    bodies.set(tokens[i + 1]?.text ?? "", [open, closeOf(tokens, open)]);
  }
  return bodies;
}

/** The member names `names` in the order `tokens[from, to)` first reads them, as `.name` or as a call `name(`. */
function firstReads(tokens: readonly Token[], [from, to]: readonly [number, number], names: readonly string[]): string[] {
  const seen: string[] = [];
  for (let i = from; i < to; i += 1) {
    const text = tokens[i]?.text ?? "";
    const read = tokens[i - 1]?.text === "." || tokens[i + 1]?.text === "(";
    if (read && names.includes(text) && !seen.includes(text)) seen.push(text);
  }
  return seen;
}

const unitKeyFile = `${kernelPrefix}state/key.ts`;

/** A unit key comparator of KD7's key-order contract: the cached reads it makes first, then the decisive ones. */
const unitKeyContracts: ReadonlyArray<Readonly<{ comparator: string; cached: readonly string[]; decisive: readonly string[] }>> = [
  { comparator: "compareUnitKey", cached: ["depth", "fingerprint"], decisive: ["compareUnitRoot", "comparePath"] },
  { comparator: "sameUnitKey", cached: [], decisive: ["compareUnitKey"] },
  { comparator: "breadthUnitKey", cached: ["depth"], decisive: ["compareUnitRoot", "sameNode", "meet"] },
];

/**
 * The TypeScript halves of KD7's spine rules for the closure's unit keys (DC4, DC20; `scripts/kernel-effects.lean` holds
 * the Lean halves): a unit key node, the only kernel value with a `jump` or a `fingerprint`, is built only by
 * `unitRoot` and `pushUnit`, so its cached depth and fingerprint are its path's by those two alone; and each unit key
 * comparator reads the fixed-size cached fields, in order, before the root or the path, which decide last.
 */
export function unitKeyFindings(tree: KernelTree): string[] {
  const label = "KD7 unit keys";
  const keys = tree.typeScript.find((source) => source.file === unitKeyFile);
  if (keys === undefined) return [`${label}: read no ${unitKeyFile}, so the guard read nothing`];
  const findings: string[] = [];
  const builders = functionBodies(keys);
  let built = 0;
  for (const source of tree.typeScript) {
    const { tokens } = source;
    for (let i = 1; i + 1 < tokens.length; i += 1) {
      const text = tokens[i]?.text;
      if ((text !== "jump" && text !== "fingerprint") || tokens[i + 1]?.text !== ":") continue;
      if (tokens[i - 1]?.text !== "{" && tokens[i - 1]?.text !== ",") continue;
      const inBuilder = source === keys && ["unitRoot", "pushUnit"].some((name) => {
        const body = builders.get(name);
        return body !== undefined && body[0] < i && i < body[1];
      });
      if (inBuilder) built += 1;
      else findings.push(`${label} ${source.file}:${tokens[i]?.line}: builds a unit key node outside unitRoot and pushUnit`);
    }
  }
  if (built === 0) findings.push(`${label}: unitRoot and pushUnit build no unit key node, so the builder rule read nothing`);
  for (const { comparator, cached, decisive } of unitKeyContracts) {
    const body = builders.get(comparator);
    if (body === undefined) {
      findings.push(`${label}: ${comparator} is not defined in ${unitKeyFile}, so its key-order contract read nothing`);
      continue;
    }
    const reads = firstReads(keys.tokens, body, [...cached, ...decisive]);
    if (cached.some((name, index) => reads[index] !== name)) {
      findings.push(`${label} ${comparator}: reads ${reads.join(", ")}, not its cached fields ${cached.join(", ")} first`);
    } else if (reads.length === cached.length) {
      findings.push(`${label} ${comparator}: reads none of ${decisive.join(", ")} last`);
    }
  }
  return findings;
}

/**
 * A use of the run log or of a unit-keyed map's order that only the named functions of one module may make; `unitKeyed`
 * holds the names the kernel declares as maps keyed by unit (`unitKeyedNames`).
 */
type OwnedUse = Readonly<{
  what: string;
  owners: Readonly<Record<string, readonly string[]>>;
  at: (tokens: readonly Token[], index: number, unitKeyed: ReadonlySet<string>) => boolean;
}>;

/**
 * The map primitives that hand out entries in key order (`state/map.ts`): on a map keyed by unit each reads its
 * iteration order, so each is held to the order owners alike.
 */
const orderReaders: ReadonlySet<string> = new Set(["orderedEntries", "orderedValues", "orderedSelect", "orderedFind"]);

/**
 * The last identifier of the first argument of the call opening at token `open`, the map an order reader's call reads
 * (`orderedSelect` and `orderedFind` take a test after it).
 */
function argumentName(tokens: readonly Token[], open: number): string {
  let name = "";
  for (let depth = 0, k = open; k < tokens.length; k += 1) {
    const text = tokens[k]?.text ?? "";
    if (text === "(") depth += 1;
    else if ((text === ")" && --depth === 0) || (text === "," && depth === 1)) return name;
    else if (tokens[k]?.kind === TokenKind.Word) name = text;
  }
  return name;
}

/**
 * The names the kernel declares as maps keyed by unit (`OrderedMap<UnitKey, …>`: a field, a parameter or a type's
 * member), the maps whose iteration order the third rule holds, as Lean's rule holds `TreeMap UnitKey` alone: a map
 * keyed otherwise, such as the issue table (DC12), is in its key order, which is no order of entry.
 */
function unitKeyedNames(tree: KernelTree): ReadonlySet<string> {
  const names = new Set<string>();
  for (const source of tree.typeScript) {
    for (const match of source.text.matchAll(/\b(\w+)\??\s*:\s*OrderedMap<\s*UnitKey\b/gu)) names.add(match[1] ?? "");
  }
  return names;
}

const ownedUses: readonly OwnedUse[] = [
  {
    what: "reads the run log through runPosition outside orderKey and runPositions",
    owners: { "step/order": ["orderKey", "runPositions"] },
    at: (tokens, index) => tokens[index]?.text === "runPosition" && tokens[index + 1]?.text === "(" &&
      tokens[index - 1]?.text !== "function",
  },
  {
    what: "reads the run log through runPositions outside compact and orderJournal",
    owners: { "step/commit": ["compact", "orderJournal"] },
    at: (tokens, index) => tokens[index]?.text === "runPositions" && tokens[index + 1]?.text === "(" &&
      tokens[index - 1]?.text !== "function",
  },
  {
    what: "reads the run log's positions outside runRecord and runPosition",
    owners: { "step/order": ["runRecord", "runPosition", "runPositions"] },
    at: (tokens, index) => tokens[index]?.text === "positions" && tokens[index - 1]?.text === ".",
  },
  {
    what: "reads the iteration order of a unit-keyed map outside the choices, the commit and allTokens",
    owners: {
      "step/order": ["tokenQueueOf", "firstBreadth", "enabledUnits", "runPositions"], "step/commit": ["byRun"], state: ["allTokens"],
      "state/busy": ["idleReportedScopes"], "state/slots": ["parkedReported"],
    },
    at: (tokens, index, unitKeyed) => orderReaders.has(tokens[index]?.text ?? "") && tokens[index + 1]?.text === "(" &&
      tokens[index - 1]?.text !== "function" && unitKeyed.has(argumentName(tokens, index + 1)),
  },
];

/**
 * The type aliases of a map keyed by unit (`type Q = OrderedMap<UnitKey, …>`, or an alias generic in the key, which a use
 * can instantiate at `UnitKey`): `unitKeyedNames` reads declarations by their text, so a name declared through an alias
 * would escape the third rule, while Lean's rule reads the type. Line and alias name of each.
 */
function unitKeyedAliases(text: string): (readonly [number, string])[] {
  const found: (readonly [number, string])[] = [];
  for (const match of text.matchAll(/\btype\s+(\w+)\s*(?:<([^>=]*)>)?\s*=\s*OrderedMap<\s*(\w+)/gu)) {
    const parameters = (match[2] ?? "").split(",").map((parameter) => parameter.trim().split(/\s/u)[0]);
    if (match[3] === "UnitKey" || parameters.includes(match[3])) {
      found.push([text.slice(0, match.index).split("\n").length, match[1] ?? ""]);
    }
  }
  return found;
}

/** The innermost top-level function of `bodies` whose body holds token `index`. */
function enclosing(bodies: Map<string, readonly [number, number]>, index: number): string | undefined {
  let found: string | undefined;
  let width = Number.POSITIVE_INFINITY;
  for (const [name, [open, close]] of bodies) {
    if (open < index && index < close && close - open < width) {
      found = name;
      width = close - open;
    }
  }
  return found;
}

/**
 * The TypeScript halves of KD7's run-log rules (DC4; `scripts/kernel-effects.lean` holds the Lean halves): the run log is
 * read only through `runPosition`, which only the token order (`orderKey`) and its batched form for the commit
 * (`runPositions`, which only `compact` and `orderJournal` call) call, and its positions only by its reader, that batched
 * form and its writer, so no unit's body reads when another ran; and no function but the
 * choices that break every tie by the key, the commit's sort by position then key and the queued tokens' multiset view
 * reads the iteration order of a map keyed by unit, and no type alias names such a map (`unitKeyedAliases`).
 */
export function runLogFindings(tree: KernelTree): string[] {
  const label = "KD7 run log";
  const findings: string[] = [];
  const owned = ownedUses.map(() => 0);
  const unitKeyed = unitKeyedNames(tree);
  for (const source of tree.typeScript) {
    if (!source.file.startsWith(kernelPrefix) || source.file === `${kernelPrefix}state/map.ts`) continue;
    for (const [line, alias] of unitKeyedAliases(source.text)) {
      findings.push(`${label} ${source.file}:${line}: aliases a map keyed by unit (${alias}), which the unit-keyed map rule reads by declaration`);
    }
    const module = moduleOf(source);
    const bodies = functionBodies(source);
    const { tokens } = source;
    for (let i = 0; i < tokens.length; i += 1) {
      ownedUses.forEach((use, rule) => {
        if (!use.at(tokens, i, unitKeyed)) return;
        const within = enclosing(bodies, i);
        if (within !== undefined && (use.owners[module] ?? []).includes(within)) owned[rule] = (owned[rule] ?? 0) + 1;
        else findings.push(`${label} ${source.file}:${tokens[i]?.line}: ${use.what}`);
      });
    }
  }
  ownedUses.forEach((use, rule) => {
    if (owned[rule] === 0) findings.push(`${label}: no owner ${use.what.replace(/ outside .*$/u, "")}, so the rule read nothing`);
  });
  return findings;
}

/** The TypeScript pairs of the raw flag's owners, `Feature.Scopes.eventStart` and `Admission.Scopes.eventSubProcess?`. */
const rawFlagOwners: Readonly<Record<string, string>> = {
  [`${kernelPrefix}feature/scopes.ts`]: "eventStart",
  [`${kernelPrefix}admission/scopes.ts`]: "eventSubProcessOf",
};

/** The IL definition and the codec, which carry the flag as data. */
const rawFlagCarriers: ReadonlySet<string> = new Set([`${kernelPrefix}il/types.ts`, `${kernelPrefix}il/codec.ts`]);

/** The opening token index of the innermost bracket of kind `open` still unclosed before `index`, or -1. */
function unclosedBefore(tokens: readonly Token[], index: number, open: string, close: string): number {
  let depth = 0;
  for (let i = index - 1; i >= 0; i -= 1) {
    const text = tokens[i]?.text;
    if (text === close) depth += 1;
    else if (text === open) {
      if (depth === 0) return i;
      depth -= 1;
    }
  }
  return -1;
}

/** The token range `[from, to)` of the `case` clause whose label ends at `colon`: up to the next label of its switch. */
function caseClause(tokens: readonly Token[], colon: number): readonly [number, number] {
  let depth = 0;
  for (let i = colon + 1; i < tokens.length; i += 1) {
    const text = tokens[i]?.text ?? "";
    if (["{", "(", "["].includes(text)) depth += 1;
    else if (["}", ")", "]"].includes(text)) {
      if (depth === 0) return [colon + 1, i];
      depth -= 1;
    } else if (depth === 0 && (text === "case" || text === "default")) return [colon + 1, i];
  }
  return [colon + 1, tokens.length];
}

/**
 * KD7's raw-flag rule (T4b D3; `rawFlagFindings` in `scripts/kernel-effects.lean` is the Lean half): only the owners'
 * pairs, `eventStart` in `feature/scopes.ts` and `eventSubProcessOf` in `admission/scopes.ts`, read an Event
 * Sub-Process's declared `interrupting`; everything else reads it through them, and through `startInterrupts`, which
 * exempts a Compensation start. The flag is reachable only on a value narrowed to `ScopeKindTag.EventSubProcess`, and
 * guards 1 and 2 leave a `switch` case the only narrowing, so each such case outside the IL definition and the codec
 * reads its discriminant only as `.start`, but in an owner, which reads `.interrupting` too; and no other mention of
 * the variant (a type naming it) lets a narrowed value leave its module. An owner that reads no flag fails, so a rename
 * cannot read as clean (guard 23).
 */
export function rawFlagFindings(tree: KernelTree): string[] {
  const label = "KD7 raw flag";
  const owners = Object.entries(rawFlagOwners).map(([file, name]) => `${name} (${file})`).join(" and ");
  const findings: string[] = [];
  const read = new Set<string>();
  for (const source of tree.typeScript) {
    if (!source.file.startsWith(kernelPrefix) || rawFlagCarriers.has(source.file)) continue;
    const { tokens } = source;
    const bodies = functionBodies(source);
    for (let i = 0; i + 2 < tokens.length; i += 1) {
      if (tokens[i]?.text !== "ScopeKindTag" || tokens[i + 1]?.text !== "." || tokens[i + 2]?.text !== "EventSubProcess") continue;
      const line = tokens[i]?.line ?? 0;
      if (tokens[i - 1]?.text !== "case" || tokens[i + 3]?.text !== ":") {
        findings.push(`${label} ${source.file}:${line}: names the Event Sub-Process variant outside a switch case, so a value narrowed to it can leave its module`);
        continue;
      }
      const body = unclosedBefore(tokens, i, "{", "}");
      const close = body - 1;
      const open = tokens[close]?.text === ")" ? unclosedBefore(tokens, close, "(", ")") : -1;
      if (open < 1 || tokens[open - 1]?.text !== "switch" || tokens[close - 1]?.text !== "tag" || tokens[close - 2]?.text !== ".") {
        findings.push(`${label} ${source.file}:${line}: an Event Sub-Process case of a switch over no \`<value>.tag\``);
        continue;
      }
      const discriminant = tokens.slice(open + 1, close - 2).map((token) => token.text);
      const owner = enclosing(bodies, i) === rawFlagOwners[source.file];
      const [from, to] = caseClause(tokens, i + 3);
      for (let j = from; j < to; j += 1) {
        if (tokens[j - 1]?.text === "." || !discriminant.every((text, k) => tokens[j + k]?.text === text)) continue;
        const after = j + discriminant.length;
        const member = tokens[after]?.text === "." ? tokens[after + 1]?.text : undefined;
        if (member === "start") continue;
        const at = tokens[j]?.line ?? line;
        if (member === "interrupting" && owner) read.add(source.file);
        else if (member === "interrupting") findings.push(`${label} ${source.file}:${at}: reads the interrupting flag outside its owners ${owners}`);
        else findings.push(`${label} ${source.file}:${at}: hands a value narrowed to the Event Sub-Process variant on, outside reading its start`);
      }
    }
  }
  for (const [file, name] of Object.entries(rawFlagOwners)) {
    if (!read.has(file)) findings.push(`${label}: the owner ${name} (${file}) reads no flag, so the rule read nothing`);
  }
  return findings;
}
