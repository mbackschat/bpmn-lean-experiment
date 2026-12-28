/**
 * Refusal tests of `admission/data.ts`: a mapping source, an Activity's default flow, a Sequence Flow condition, an
 * element's origin and an ItemAwareElement's declared typing each refuse with one stable code. Only a Simple Boolean condition is read in the kernel, so a
 * literal, variable or foreign condition on a gateway candidate is refused.
 */
import {
  activity, append, boundary, callWork, catchEvent, choice, computed, conditionOn, definitionRef, duration, elementId, end, flow, foreign, itemDecl,
  itemRef, juel, literalValue, bool, loop, mapping, message, structuredMapping, receiveWork, refusalTests, scope, simpleBoolean, start, task, text, userWork,
  variable, withFlows, withOptions, withOrigin,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

/** `T` becomes an exclusive gateway whose only candidate is `f2`, the one flow a condition may sit on. */
const gatewayWith = (conditionExpression: Json) => (program: Json): Json => conditionOn(choice(["f2"])(program), "f2", conditionExpression);

const userTaskMapping = (source: Json) => task(activity("T", userWork(), { inputs: [mapping("x", source)] }));

/** The same construct under `Evaluator.juel`. */
const underJuel = (mutate: (program: Json) => Json) => (program: Json): Json => withOptions(mutate(program), { evaluator: "juel" });
const a = { identifier: { name: "a" } };
const one = { integer: { digits: "1" } };
/** `${a + 1}`, admitted at Core. */
const admittedJuel = juel(a, one, { binary: { payload: { op: "add", left: 0, right: 1 } } });
/** The table of `1 + 1 + …`, `levels` levels deep on its left side alone. */
const sumOf = (levels: number): Json[] => [one, ...Array.from({ length: levels - 1 }, (_, at) =>
  [one, { binary: { payload: { op: "add", left: 2 * at, right: 2 * at + 1 } } }]).flat()];
/** The table of `a.concat(a.concat(…))`, `levels` levels deep on its last side alone. */
const concatOf = (levels: number): Json[] => [...Array.from({ length: levels }, () => a), ...Array.from({ length: levels - 1 }, (_, at) =>
  ({ call: { payload: { receiver: levels - 2 - at, target: "concat", args: [levels - 1 + at] } } }))];
/** A composite text of `parts` parts: one node more than it has parts, two levels deep. */
const partsOf = (parts: number): Json[] => [...Array.from({ length: parts }, () => ({ text: { value: "a" } })),
  { composite: { parts: Array.from({ length: parts }, (_, at) => at) } }];
/** `1`, then `levels` sums of the node before with itself: `levels + 1` nodes, which an evaluation visits `2^(levels + 1) - 1` times. */
const doublingsOf = (levels: number): Json[] => [one, ...Array.from({ length: levels }, (_, at) =>
  ({ binary: { payload: { op: "add", left: at, right: at } } }))];
const informal = { unread: { form: { informal: { body: "the order is approved" } } } };
const resource = { unread: { form: { resource: { payload: { language: "javascript", resource: "approved.js", body: "" } } } } };
const unsourced = { unread: { form: "unsourced" } };
/** A condition whose own element names `javascript`, inline and as a resource (`Kernel.Expression.script`). */
const inlineScript = { script: { format: "javascript", source: { inline: { text: "a > 1" } } } };
const resourceScript = { script: { format: "javascript", source: { resource: { name: "approved.js" } } } };
const juelInput = (...nodes: Json[]) => underJuel(userTaskMapping(juel(...nodes)));
const dueIn = (...nodes: Json[]) => underJuel(task(activity("T", userWork({ dueDate: computed(juel(...nodes)) }))));
/** `dateTime().plusDays(days).toDate()`. */
const daysFromNow = (days: Json): Json[] => [{ function: { payload: { qualifier: null, name: "dateTime", args: [] } } }, days,
  { call: { payload: { receiver: 0, target: "plusDays", args: [1] } } }, { call: { payload: { receiver: 2, target: "toDate", args: [] } } }];
/** The same construct where the profile builds structured parameters (CIB-EXT-0063). */
const built = (mutate: (program: Json) => Json) => (program: Json): Json => withOptions(mutate(program), { structuredParameters: "built" });

/**
 * `T` calls `Q`, carried as the copy of deployment 2 that assembly renamed with `suffix`: `QS → QT → QE`, where `QT`
 * hosts a timer boundary `QB` whose source identifier is `boundarySource`.
 */
const callsCopy = (suffix: string, boundarySource = "QB") => (program: Json): Json => {
  const id = (source: string): string => `${source}${suffix}`;
  const authored = (element: Json, source: string): Json => withOrigin(element, { definition: null, sourceId: source });
  const late = boundary(id("QB"), duration("PT1M"), { sourceId: boundarySource });
  const called = task(activity("T", callWork({ calledElement: text("Q") })))(program);
  return {
    ...withFlows(append(called, authored(start(id("QS")), "QS"), authored(activity(id("QT"), "manual", { boundaries: [late] }), "QT"),
      authored(end(id("QE")), "QE")), flow(id("q1"), id("QS"), id("QT")), flow(id("q2"), id("QT"), id("QE")),
    flow(id("q3"), id("QB"), id("QE"))),
    processes: [{ definition: definitionRef("Q", { deployment: 2 }), children: [id("QS"), id("QT"), id("QE")], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  };
};

/**
 * `T` calls the carried process `Q` (`QS → QE`) with the variable copies `copies`, read under the profile's
 * `deploymentErrors`.
 */
const copying = (copies: Json, deploymentErrors: string) => (program: Json): Json => {
  const called = task(activity("T", callWork({ calledElement: text("Q"), ...copies })))(withOptions(program, { deploymentErrors }));
  return { ...withFlows(append(called, start("QS"), end("QE")), flow("q1", "QS", "QE")),
    processes: [{ definition: definitionRef("Q"), children: ["QS", "QE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] };
};

/** `T` becomes a Sub-Process declaring `items`, with the envelope `env`, whose instance runs `TS → inner → TE`. */
const declaring = (items: string[], inner: Json, env: Json = {}) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded", { items }, env))(program), start("TS", null, [], "T"), inner, end("TE", "none", "T")),
    flow("t1", "TS", elementId(inner)), flow("t2", elementId(inner), "TE"));
const association = (target: string, source: string, dialect = "dataAssociation"): Json => mapping(target, variable(source), dialect);
/** A structured value: a `camunda:list` of the one leaf `true`. */
const listOfTrue: Json[] = [{ value: { body: literalValue(bool(true)) } }, { list: { items: [0] } }];
const trueLeaf: Json = { value: { body: literalValue(bool(true)) } };
const scriptNode: Json = { script: { payload: { format: "javascript", source: "1", resource: null } } };
/** A `camunda:map` with the one entry `sum` naming node 0. */
const sumMap: Json = { map: { entries: [{ key: "sum", keyValue: literalValue({ kind: "string", value: "sum" }), value: 0 }] } };
/** A holder of two `true` leaves (`ParameterNode.several`). */
const severalTrue: Json[] = [trueLeaf, trueLeaf, { several: { values: [0, 1] } }];
/** A `camunda:map` of the one entry `key ↦ true`, its key read as `keyValue`. */
const keyed = (keyValue: Json, key = "k"): Json[] => [trueLeaf, { map: { entries: [{ key, keyValue, value: 0 }] } }];
/** A `camunda:list` of `count` `true` leaves. */
const listOf = (count: number): Json[] =>
  [...Array.from({ length: count }, () => trueLeaf), { list: { items: Array.from({ length: count }, (_, index) => index) } }];
/** `levels` Lists nested in one another around one `true` leaf. */
const nestedLists = (levels: number): Json[] =>
  [trueLeaf, ...Array.from({ length: levels }, (_, index) => ({ list: { items: [index] } }))];
/** A `camunda:map` of `count` entries with `distinct` key texts, the later ones repeating the last text. */
const mapOf = (count: number, distinct: number): Json[] => [trueLeaf, { map: { entries: Array.from({ length: count }, (_, index) => {
  const key = `k${String(Math.min(index, distinct - 1))}`;
  return { key, keyValue: literalValue({ kind: "string", value: key }), value: 0 };
}) } }];
/** `T` becomes a catch of `M` whose one output parameter is structured as `nodes`, built, under `deploymentErrors`. */
const caught = (nodes: Json[], deploymentErrors = "bpmnValidity") => built((program: Json): Json =>
  withOptions(task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [structuredMapping("items", nodes)]))(program), { deploymentErrors }));
/** `T` becomes a Sub-Process whose inputs are `inputs`, their targets its local variables, running `TS → W → TE`. */
const inputScope = (inputs: Json[]) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded", { localVariables: inputs.map((input) => String(input.target)) }, { inputs }))(program),
    start("TS", null, [], "T"), activity("W", userWork(), {}, "T"), end("TE", "none", "T")), flow("t1", "TS", "W"), flow("t2", "W", "TE"));
const reviewWith = (env: Json): Json => activity("W", userWork(), env, "T");
const review = reviewWith({});
const collection = (name: string): Json =>
  ({ multiInstance: loop({ count: { collection: { items: variable(name) } }, outputDataItem: null }) });

/** The root process declares `declarations` (`Program.declarations`). */
const declares = (...declarations: Json[]) => (program: Json): Json => ({ ...program, declarations });
/** `T` becomes a looping User Task with `association` folded into its loop. */
const folding = (association: Json) => task(activity("T", userWork(), { multiInstance: loop({ associations: [association] }) }));
/** `T` reads the root's `D` into its own Data Input `I`, each declared as given. */
const readsInto = (source: Json, target: Json) => (program: Json): Json =>
  declares(source, target)(task(activity("T", userWork(), { inputs: [association("I", "D")] }))(program));
/** The Message `M` carrying the ItemDefinition `Order`. */
const order = { messageRef: "M", name: text("M"), itemRef: itemRef("Order") };
/** `T` becomes a catch of `M` whose Data Output `outputDecl` is written by the name `part` into the root's `Target`. */
const catchesInto = (outputDecl: Json, target: Json) => (program: Json): Json => {
  const caught = catchEvent("T", message(order), [association("Target", "part")]);
  const role = ((caught.event as Json).payload as Json).role as { catch: { subscription: Json } };
  role.catch.subscription = { ...role.catch.subscription, dataOutputs: [outputDecl] };
  return declares(target)(task(caught)(program));
};
/** `T` becomes a Receive Task of `M` whose Data Output `outputDecl` is written into the root's `Target`. */
const receivesInto = (outputDecl: Json, target: Json) => (program: Json): Json =>
  declares(target)(task(activity("T", receiveWork(order, false, { dataOutputs: [outputDecl], outputSets: 1 }),
    { outputs: [association("Target", "Out")] }))(program));
/** `callsCopy("@2")` whose called process `Q` declares `declarations`. */
const calledDeclares = (...declarations: Json[]) => (program: Json): Json => {
  const called = callsCopy("@2")(program);
  return { ...called, processes: (called.processes as Json[]).map((process) => ({ ...process, declarations })) };
};

export const rows: readonly Row[] = [
  {
    code: "data.itemInaccessible",
    description: "a Sub-Process's Data Output Association target naming its own Property, which its outputs write outside it",
    mutate: declaring(["P"], review, { outputs: [association("P", "y")] }),
    control: declaring(["P"], review, { outputs: [association("z", "P")] }),
  },
  {
    code: "data.itemInaccessible",
    description: "a Sub-Process's Data Input Association source naming its own Data Object, which its inputs read outside it",
    mutate: declaring(["P"], review, { inputs: [association("x", "P")] }),
    control: declaring(["P"], review, { inputs: [association("x", "Q")] }),
  },
  {
    // A CIB mapping names a variable and not the item, which would hide it; `item-named-outside.test.ts` has every other place.
    code: "data.itemNamedOutside",
    description: "a Sub-Process's input parameter reading a variable named like its own Data Object",
    mutate: declaring(["P"], review, { inputs: [association("x", "P", "ioParameter")] }),
    control: declaring(["P"], review, { inputs: [association("x", "Q", "ioParameter")] }),
  },
  {
    code: "data.itemInaccessible",
    description: "a Multi-Instance Sub-Process's collection naming its own Data Object",
    mutate: declaring(["P"], review, collection("P")),
    control: declaring(["P"], review, collection("Q")),
  },
  {
    code: "data.scopedItem",
    description: "a compensation handler's Data Output Association target naming its Sub-Process's Property",
    mutate: declaring(["P"], reviewWith({ forCompensation: true, outputs: [association("P", "y")] })),
    control: declaring(["P"], reviewWith({ outputs: [association("P", "y")] })),
  },
  {
    code: "mapping.expression",
    description: "a User Task input mapping with a JUEL source under Simple Boolean",
    mutate: userTaskMapping(admittedJuel),
    control: underJuel(userTaskMapping(admittedJuel)),
  },
  {
    code: "expression.juel.syntax",
    description: "a CIB mapping whose JUEL text the reader could not parse",
    mutate: underJuel(userTaskMapping(foreign())),
    control: underJuel(userTaskMapping(admittedJuel)),
  },
  {
    code: "expression.juel.site",
    description: "a Data Association mapping with a JUEL source",
    mutate: underJuel(task(activity("T", userWork(), { inputs: [mapping("x", admittedJuel, "dataAssociation")] }))),
    control: underJuel(task(activity("T", userWork(), { inputs: [mapping("x", variable("y"), "dataAssociation")] }))),
  },
  {
    code: "expression.outsideJuel",
    description: "a Simple Boolean mapping source under JUEL",
    mutate: underJuel(userTaskMapping(simpleBoolean())),
    control: underJuel(userTaskMapping(admittedJuel)),
  },
  {
    code: "value.date",
    description: "a literal Date inside a List",
    mutate: userTaskMapping(literalValue({ kind: "list", value: [{ kind: "date", epochMs: "0" }] })),
    control: userTaskMapping(literalValue({ kind: "list", value: [{ kind: "double", bits: "4607182418800017408" }] })),
  },
  {
    code: "value.opaque",
    description: "a literal opaque value inside a Map",
    mutate: userTaskMapping(literalValue({ kind: "map", value: [{ name: "f", value: { kind: "opaque", type: "file", digest: "d", size: 1 } }] })),
    control: userTaskMapping(literalValue({ kind: "map", value: [{ name: "f", value: { kind: "string", value: "d" } }] })),
  },
  {
    code: "value.date",
    description: "a literal Date",
    mutate: userTaskMapping(literalValue({ kind: "date", epochMs: "0" })),
    control: userTaskMapping(literalValue({ kind: "integer", value: 0 })),
  },
  {
    code: "expression.juel.floatLiteral",
    description: "a floating literal of more than 4,096 digits",
    mutate: juelInput({ float: { lexeme: `1.${"0".repeat(4096)}` } }),
    control: juelInput({ float: { lexeme: `1.${"0".repeat(4095)}` } }),
  },
  {
    code: "expression.juel.malformed",
    description: "a floating lexeme Java does not read",
    mutate: juelInput({ float: { lexeme: "1.5x" } }),
    control: juelInput(a, { float: { lexeme: "1.5" } }, { binary: { payload: { op: "div", left: 0, right: 1 } } }),
  },
  {
    code: "expression.juel.depth",
    description: "a sum nested one level deeper than an expression may be",
    mutate: juelInput(...sumOf(201)),
    control: juelInput(...sumOf(200)),
  },
  {
    code: "expression.juel.depth",
    description: "a call whose arguments nest one level deeper than an expression may be",
    mutate: juelInput(...concatOf(201)),
    control: juelInput(...concatOf(200)),
  },
  {
    // Deeper than the evaluator's own stack holds, and as deep in a condition as in a mapping.
    code: "expression.juel.depth",
    description: "a condition of 5,000 levels",
    mutate: underJuel(gatewayWith(juel(...sumOf(5000)))),
    control: underJuel(gatewayWith(juel(...sumOf(200)))),
  },
  {
    code: "expression.juel.visits",
    description: "a composite of 1,000 parts, one node more than an evaluation may visit",
    mutate: juelInput(...partsOf(1000)),
    control: juelInput(...partsOf(999)),
  },
  {
    // A shared child counts each time it is visited: nine doublings of one node are 1,023 visits by 10 nodes.
    code: "expression.juel.visits",
    description: "a sum that doubles itself nine times",
    mutate: juelInput(...doublingsOf(9)),
    control: juelInput(...doublingsOf(8)),
  },
  {
    // 2^200 visits: the count stops at the limit and is no work of its own.
    code: "expression.juel.visits",
    description: "a condition that doubles itself as deep as an expression may nest",
    mutate: underJuel(gatewayWith(juel(...doublingsOf(199)))),
    control: underJuel(gatewayWith(juel(...doublingsOf(8)))),
  },
  {
    // The depth decides before the visits do.
    code: "expression.juel.depth",
    description: "a sum that doubles itself one level deeper than an expression may nest",
    mutate: juelInput(...doublingsOf(200)),
  },
  {
    // The first refused node decides before the depth does.
    code: "expression.juel.function",
    description: "a function call above a sum too deep",
    mutate: juelInput(...sumOf(5000), { function: { payload: { qualifier: null, name: "currentUser", args: [] } } }),
  },
  {
    code: "expression.juel.function",
    description: "a function call",
    mutate: juelInput({ function: { payload: { qualifier: null, name: "currentUser", args: [] } } }),
    control: juelInput(a),
  },
  {
    code: "expression.juel.dateTime",
    description: "a due date from dateTime() without toDate()",
    mutate: dueIn({ function: { payload: { qualifier: null, name: "dateTime", args: [] } } }),
    control: dueIn({ function: { payload: { qualifier: null, name: "now", args: [] } } }),
  },
  {
    code: "expression.juel.dateCount",
    description: "a due date a text of days from now",
    mutate: dueIn(...daysFromNow({ stringLiteral: { value: "1" } })),
    control: dueIn(...daysFromNow(one)),
  },
  {
    code: "expression.juel.dateUse",
    description: "a due date that joins now() to a text",
    mutate: dueIn({ function: { payload: { qualifier: null, name: "now", args: [] } } }, { text: { value: "at " } }, { composite: { parts: [1, 0] } }),
    control: dueIn({ function: { payload: { qualifier: null, name: "now", args: [] } } }),
  },
  {
    code: "expression.juel.method",
    description: "a call of an unlisted method",
    mutate: juelInput(a, { call: { payload: { receiver: 0, target: "getClass", args: [] } } }),
    control: juelInput(a, { call: { payload: { receiver: 0, target: "length", args: [] } } }),
  },
  {
    code: "expression.juel.computedMethod",
    description: "a method named by a bracket",
    mutate: juelInput(a, { stringLiteral: { value: "length" } }, { computedCall: { payload: { receiver: 0, name: 1, args: [] } } }),
    control: juelInput(a, { stringLiteral: { value: "length" } }, { bracket: { base: 0, property: 1 } }),
  },
  {
    code: "expression.juel.malformed",
    description: "a child that is not an earlier node",
    mutate: juelInput({ binary: { payload: { op: "add", left: 1, right: 2 } } }, a, one),
    control: juelInput(a, one, { binary: { payload: { op: "add", left: 0, right: 1 } } }),
  },
  {
    code: "expression.juel.malformed",
    description: "an integer lexeme beyond Long",
    mutate: juelInput({ integer: { digits: "9223372036854775808" } }),
    control: juelInput({ integer: { digits: "9223372036854775807" } }),
  },
  {
    code: "expression.juel.method",
    description: "a listed method name with an argument count it has no overload for",
    mutate: juelInput(a, { call: { payload: { receiver: 0, target: "length", args: [0] } } }),
    control: juelInput(a, { call: { payload: { receiver: 0, target: "length", args: [] } } }),
  },
  {
    code: "expression.juel.malformed",
    description: "an empty node table",
    mutate: underJuel(userTaskMapping(juel())),
    control: juelInput(a),
  },
  {
    code: "expression.juel.engineContext",
    description: "the engine object `execution` as a variable read",
    mutate: underJuel(userTaskMapping(variable("execution"))),
    control: underJuel(userTaskMapping(variable("y"))),
  },
  {
    code: "expression.juel.engineContext",
    description: "the engine object `task` as a JUEL identifier",
    mutate: juelInput({ identifier: { name: "task" } }, { dot: { base: 0, property: "id" } }),
    control: juelInput(a, { dot: { base: 0, property: "id" } }),
  },
  {
    code: "expression.juel.multiInstanceCounter",
    description: "a Multi-Instance counter outside the Multi-Instance level",
    mutate: juelInput({ identifier: { name: "loopCounter" } }, one, { binary: { payload: { op: "add", left: 0, right: 1 } } }),
    control: juelInput(a, one, { binary: { payload: { op: "add", left: 0, right: 1 } } }),
  },
  {
    code: "expression.outsideJuel",
    description: "a Simple Boolean condition under JUEL",
    mutate: underJuel(gatewayWith(simpleBoolean())),
    control: underJuel(gatewayWith(variable("flag"))),
  },
  {
    code: "flow.condition.foreign",
    description: "a JUEL condition under Simple Boolean",
    mutate: gatewayWith(admittedJuel),
    control: underJuel(gatewayWith(admittedJuel)),
  },
  {
    code: "mapping.expression",
    description: "a User Task input mapping with a foreign source",
    mutate: userTaskMapping(foreign()),
    control: userTaskMapping(variable("y")),
  },
  {
    code: "mapping.expression",
    description: "a User Task output mapping with a foreign source",
    mutate: task(activity("T", userWork(), { outputs: [mapping("x", foreign())] })),
    control: task(activity("T", userWork(), { outputs: [mapping("x", variable("y"))] })),
  },
  {
    code: "flow.condition.foreign",
    description: "a gateway candidate whose condition is a literal",
    mutate: gatewayWith(literalValue(bool(true))),
    control: gatewayWith(simpleBoolean()),
  },
  {
    code: "flow.condition.foreign",
    description: "a gateway candidate whose condition is a variable read",
    mutate: gatewayWith(variable("flag")),
    control: gatewayWith(simpleBoolean()),
  },
  {
    code: "flow.condition.foreign",
    description: "a gateway candidate whose condition is a foreign expression",
    mutate: gatewayWith(foreign()),
    control: gatewayWith(simpleBoolean()),
  },
  {
    code: "element.origin.sourceId",
    description: "an element whose source identifier differs from its header identifier",
    mutate: task(withOrigin(activity("T", "manual"), { definition: null, sourceId: "Other" })),
  },
  {
    code: "element.origin.sourceId",
    description: "a copy's element renamed with a deploy ordinal other than its process's",
    mutate: callsCopy("@3"),
    control: callsCopy("@2"),
  },
  {
    code: "element.origin.sourceId",
    description: "a copy's element left with its authored identifier",
    mutate: callsCopy(""),
    control: callsCopy("@2"),
  },
  {
    // Two elements of one process from one authored element, which `Proofs.Former.PublicIdsApart` excludes.
    code: "element.origin.sourceId",
    description: "a copy holding both its renamed element and one left with the same authored identifier",
    mutate: (program) => {
      const copy = callsCopy("@2")(program);
      const left = withOrigin(activity("QT", "manual", { incoming: [], outgoing: [] }), { definition: null, sourceId: "QT" });
      return { ...append(copy, left),
        processes: (copy.processes as Json[]).map((process) => ({ ...process, children: [...(process.children as string[]), "QT"] })) };
    },
    control: callsCopy("@2"),
  },
  {
    code: "element.origin.sourceId",
    description: "a root process element renamed as a copy's would be",
    mutate: (program) => withFlows(task(withOrigin(activity("T@2", "manual"), { definition: null, sourceId: "T" }))(program),
      flow("f1@2", "S", "T@2"), flow("f2@2", "T@2", "E")),
  },
  {
    code: "element.origin.sourceId",
    description: "a boundary whose source identifier differs from its identifier renamed by its copy's deployment",
    mutate: callsCopy("@2", "Other"),
    control: callsCopy("@2"),
  },
  {
    code: "element.origin.definition",
    description: "an element bound to a definition",
    mutate: task(withOrigin(activity("T", "manual"), {
      definition: { key: "Q", namespace: null, version: null, versionTag: null, deployment: null, tenant: null, sourceSha256: null },
      sourceId: "T",
    })),
  },
  {
    code: "mapping.structuredParameter",
    description: "a structured input parameter where the profile builds none",
    mutate: task(activity("T", userWork(), { inputs: [structuredMapping("items", listOfTrue)] })),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", listOfTrue)] }))),
  },
  {
    code: "mapping.structuredParameter",
    description: "a catch Event's structured output parameter where the profile builds none",
    mutate: task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [structuredMapping("items", listOfTrue)])),
    control: built(task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [structuredMapping("items", listOfTrue)]))),
  },
  // Where the profile builds them, a structured parameter is admitted where each leaf passes the scalar parameter rule
  // and each key is literal text (CIB-EXT-0063); what it cannot build is refused at its own mapping.
  {
    code: "mapping.parameter.script",
    description: "an output parameter whose value is a camunda:map holding a camunda:script",
    mutate: built(task(activity("T", userWork(), { outputs: [structuredMapping("totals", [scriptNode, sumMap])] }))),
    control: built(task(activity("T", userWork(), { outputs: [structuredMapping("totals", [{ value: { body: literalValue(bool(true)) } }, sumMap])] }))),
  },
  {
    code: "mapping.parameter.script",
    description: "an input parameter whose whole value is a camunda:script, a one-node table",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("total", [scriptNode])] }))),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("total", [{ value: { body: literalValue(bool(true)) } }])] }))),
  },
  {
    // R-A Q1: the Sub-Process's local variable is its one input's target, structured or not.
    code: "mapping.parameter.script",
    description: "a Sub-Process whose only input parameter is structured and holds a camunda:script",
    mutate: built(inputScope([structuredMapping("items", [scriptNode, { list: { items: [0] } }])])),
    control: built(inputScope([structuredMapping("items", listOfTrue)])),
  },
  {
    // The refusal sits at the structured mapping's place: a refused input before it decides first.
    code: "mapping.local",
    description: "a structured input parameter after an input refused on its own",
    mutate: built(task(activity("T", userWork(), { inputs: [mapping("a", variable("x"), "ioParameter", [], true), structuredMapping("items", listOfTrue)] }))),
    control: built(task(activity("T", userWork(), { inputs: [mapping("a", variable("x")), structuredMapping("items", listOfTrue)] }))),
  },
  {
    code: "mapping.structuredParameter.keyExpression",
    description: "a camunda:map entry whose key is an expression",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(variable("k")))] }))),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(literalValue({ kind: "string", value: "k" })))] }))),
  },
  {
    code: "expression.juel.engineContext",
    description: "a structured leaf reading what no scalar parameter may read",
    mutate: built(underJuel(task(activity("T", userWork(), { inputs: [structuredMapping("items", [{ value: { body: variable("execution") } }, { list: { items: [0] } }])] })))),
    control: built(underJuel(task(activity("T", userWork(), { inputs: [structuredMapping("items", [{ value: { body: variable("order") } }, { list: { items: [0] } }])] })))),
  },
  {
    code: "mapping.expression",
    description: "a structured JUEL leaf under the Simple Boolean evaluator",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", [{ value: { body: admittedJuel } }, { list: { items: [0] } }])] }))),
    control: built(underJuel(task(activity("T", userWork(), { inputs: [structuredMapping("items", [{ value: { body: admittedJuel } }, { list: { items: [0] } }])] })))),
  },
  {
    code: "mapping.structuredParameter.malformed",
    description: "a structured value whose list names a later node",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", [{ list: { items: [1] } }, { value: { body: literalValue(bool(true)) } }])] }))),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", listOfTrue)] }))),
  },
  {
    code: "mapping.structuredParameter.malformed",
    description: "a structured value without nodes",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", [])] }))),
  },
  {
    code: "mapping.structuredParameter.severalValues",
    description: "a parameter holding two values under the standards reading",
    mutate: built((program) => withOptions(task(activity("T", userWork(), { inputs: [structuredMapping("items", severalTrue)] }))(program), { deploymentErrors: "bpmnValidity" })),
  },
  {
    code: "deployment.parameter.severalValues",
    description: "a parameter holding two values, which CIB refuses deploying",
    mutate: built((program) => withOptions(task(activity("T", userWork(), { inputs: [structuredMapping("items", severalTrue)] }))(program), { deploymentErrors: "cibDeployment" })),
  },
  {
    code: "deployment.parameter.entryKey",
    description: "a camunda:map entry without a key, which CIB refuses deploying",
    mutate: built((program) => withOptions(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(literalValue({ kind: "string", value: "" }), ""))] }))(program), { deploymentErrors: "cibDeployment" })),
    control: built((program) => withOptions(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(literalValue({ kind: "string", value: "k" })))] }))(program), { deploymentErrors: "cibDeployment" })),
  },
  {
    // The Camunda extension declares `camunda:key` required (`CamundaEntryImpl.java:46-48`), so no profile reads a
    // keyless entry; the reader carries a missing key as `""`, which CIB refuses alike.
    code: "mapping.structuredParameter.entryKey",
    description: "a camunda:map entry without a key under the standards reading",
    mutate: built((program) => withOptions(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(literalValue({ kind: "string", value: "" }), ""))] }))(program), { deploymentErrors: "bpmnValidity" })),
    control: built((program) => withOptions(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(literalValue({ kind: "string", value: "k" })))] }))(program), { deploymentErrors: "bpmnValidity" })),
  },
  {
    code: "mapping.structuredParameter.entryKey",
    description: "a keyless camunda:map entry nested in a catch Event's structured output under the standards reading",
    mutate: built(task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [structuredMapping("items", [...keyed(literalValue({ kind: "string", value: "" }), ""), { list: { items: [1] } }])]))),
    control: built(task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [structuredMapping("items", [...keyed(literalValue({ kind: "string", value: "k" })), { list: { items: [1] } }])]))),
  },
  {
    // The deployment rule decides before the script refusal every profile makes.
    code: "deployment.parameter.scriptFormat",
    description: "a camunda:script value without a scriptFormat, which CIB refuses deploying",
    mutate: built((program) => withOptions(task(activity("T", userWork(), { outputs: [structuredMapping("totals", [{ script: { payload: { format: "", source: "1", resource: null } } }, sumMap])] }))(program), { deploymentErrors: "cibDeployment" })),
  },
  {
    code: "mapping.structuredParameter.bounds",
    description: "a list with one member more than the bounds admit",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", listOf(33))] }))),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", listOf(32))] }))),
  },
  {
    code: "mapping.structuredParameter.bounds",
    description: "lists nested one level deeper than the bounds admit",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", nestedLists(5))] }))),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", nestedLists(4))] }))),
  },
  {
    // A repeated key text is one entry, so 33 entries with one repeat are 32 members.
    code: "mapping.structuredParameter.bounds",
    description: "a map with one distinct key more than the bounds admit",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("m", mapOf(33, 33))] }))),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("m", mapOf(33, 32))] }))),
  },
  {
    code: "mapping.structuredParameter.bounds",
    description: "a map key text over the bounds' text bytes",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(literalValue({ kind: "string", value: "k" }), "k".repeat(1025)))] }))),
    control: built(task(activity("T", userWork(), { inputs: [structuredMapping("m", keyed(literalValue({ kind: "string", value: "k" }), "k".repeat(1024)))] }))),
  },
  {
    code: "mapping.parameter.script",
    description: "a catch Event's structured output parameter holding a camunda:script",
    mutate: built(task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [structuredMapping("items", [scriptNode, { list: { items: [0] } }])]))),
    control: built(task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [structuredMapping("items", listOfTrue)]))),
  },
  // A catch Event's output parameters pass the same parameter checks as an Activity's, in the same order.
  {
    code: "mapping.structuredParameter.bounds",
    description: "a catch Event's structured output with one list member more than the bounds admit",
    mutate: caught(listOf(33)),
    control: caught(listOf(32)),
  },
  {
    code: "mapping.structuredParameter.severalValues",
    description: "a catch Event's structured output holding two values under the standards reading",
    mutate: caught(severalTrue),
    control: caught(listOfTrue),
  },
  {
    code: "deployment.parameter.severalValues",
    description: "a catch Event's structured output holding two values, which CIB refuses deploying",
    mutate: caught(severalTrue, "cibDeployment"),
    control: caught(listOfTrue, "cibDeployment"),
  },
  {
    code: "deployment.parameter.scriptFormat",
    description: "a catch Event's structured output holding a camunda:script without a scriptFormat, which CIB refuses deploying",
    mutate: caught([{ script: { payload: { format: "", source: "1", resource: null } } }, sumMap], "cibDeployment"),
  },
  {
    code: "mapping.structuredParameter.keyExpression",
    description: "a catch Event's structured output with a camunda:map entry whose key is an expression",
    mutate: caught(keyed(variable("k"))),
    control: caught(keyed(literalValue({ kind: "string", value: "k" }))),
  },
  {
    code: "deployment.parameter.entryKey",
    description: "a catch Event's structured output with a keyless camunda:map entry, which CIB refuses deploying",
    mutate: caught(keyed(literalValue({ kind: "string", value: "" }), ""), "cibDeployment"),
    control: caught(keyed(literalValue({ kind: "string", value: "k" })), "cibDeployment"),
  },
  // No syntax writes a structured source outside `ioParameter`; the IL carries the shape and refuses it.
  {
    code: "mapping.structuredParameter.dialect",
    description: "a Data Association whose source is structured",
    mutate: built(task(activity("T", userWork(), { inputs: [structuredMapping("items", listOfTrue, "dataAssociation")] }))),
  },
  {
    code: "mapping.structuredParameter.dialect",
    description: "a Call's camunda:in copy whose source is structured",
    mutate: built(copying({ inputs: [structuredMapping("items", listOfTrue, "callVariable")] }, "bpmnValidity")),
    control: copying({ inputs: [mapping("items", literalValue(bool(true)), "callVariable")] }, "bpmnValidity"),
  },
  // BPMN 2.0.2 Tables 10.52, 10.59, 10.60: an ItemAwareElement's `isCollection` equals its ItemDefinition's.
  {
    code: "data.itemCollection",
    description: "a Data Object declared a single value whose ItemDefinition is a collection",
    mutate: declares(itemDecl("D", itemRef("Orders", true), false)),
    control: declares(itemDecl("D", itemRef("Orders", true), true)),
  },
  {
    // A Property has no `isCollection`, so its ItemDefinition's flag is unchecked.
    code: "data.itemCollection",
    description: "a Data Input declared a collection whose ItemDefinition is a single value, beside a Property of it",
    mutate: declares(itemDecl("P", itemRef("Order"), null), itemDecl("I", itemRef("Order"), true)),
    control: declares(itemDecl("P", itemRef("Order"), null), itemDecl("I", itemRef("Order"), false)),
  },
  {
    code: "data.itemCollection",
    description: "a called process's Data Object whose isCollection differs from its ItemDefinition's",
    mutate: calledDeclares(itemDecl("D", itemRef("Orders", true), false)),
    control: calledDeclares(itemDecl("D", itemRef("Orders", true), true)),
  },
  {
    code: "data.itemCollection",
    description: "a catch Event's Data Output declared a collection of a single-valued ItemDefinition",
    mutate: catchesInto(itemDecl("Out", itemRef("Order"), true, "part"), itemDecl("Target")),
    control: catchesInto(itemDecl("Out", itemRef("Order"), false, "part"), itemDecl("Target")),
  },
  {
    code: "data.itemCollection",
    description: "a Receive Task's Data Output declared a collection of a single-valued ItemDefinition",
    mutate: receivesInto(itemDecl("Out", itemRef("Order"), true), itemDecl("Target")),
    control: receivesInto(itemDecl("Out", itemRef("Order"), false), itemDecl("Target")),
  },
  // BPMN 2.0.2 Tables 10.53 and 12.21: a Data Object Reference without its Data Object names no item.
  {
    code: "data.objectReferenceUnbound",
    description: "a Data Object Reference that references no Data Object, which an association reads",
    mutate: declares({ ...itemDecl("Ref"), collection: null, unboundReference: true }),
    control: declares({ ...itemDecl("Ref"), collection: null }),
  },
  // BPMN 2.0.2 §10.4.2: a Data Store's data persists beyond the Process, which no instance variable holds.
  {
    code: "data.store",
    description: "a Data Store Reference that references no Data Store, which an association reads",
    mutate: declares({ ...itemDecl("Ref"), collection: null, dataStore: { store: null } }),
    control: declares({ ...itemDecl("Ref"), collection: null }),
  },
  {
    code: "data.store",
    description: "a Data Store Reference to a Data Store, refused before its isCollection is compared",
    mutate: declares({ ...itemDecl("Ref", itemRef("Order", true)), dataStore: { store: "Db" } }),
    control: declares({ ...itemDecl("Ref", itemRef("Order", true)), collection: true }),
  },
  // BPMN 2.0.2 §10.4.2: no Data Association fills an unassociated Data Input nor reads an unassociated Data Output.
  {
    code: "data.ioUnassociated",
    description: "an Activity's Data Input that no Data Association or loop reference binds",
    mutate: declares({ ...itemDecl("I"), unassociated: true }),
    control: declares(itemDecl("I")),
  },
  // BPMN 2.0.2 §10.4.1: a Data Association links one ItemDefinition or carries a transformation.
  {
    code: "data.associationItem",
    description: "a Data Input Association between two different ItemDefinitions",
    mutate: readsInto(itemDecl("D", itemRef("Order")), itemDecl("I", itemRef("Invoice"))),
    control: readsInto(itemDecl("D", itemRef("Order")), itemDecl("I", itemRef("Order"))),
  },
  {
    // §10.4.1: an ItemAwareElement "MAY be underspecified", so an untyped endpoint is admitted.
    code: "data.associationItem",
    description: "a Data Input Association from a typed source, refused against another type and admitted untyped",
    mutate: readsInto(itemDecl("D", itemRef("Order")), itemDecl("I", itemRef("Invoice"))),
    control: readsInto(itemDecl("D", itemRef("Order")), itemDecl("I")),
  },
  {
    code: "data.associationItem",
    description: "a catch Event's Data Output Association, read by the Data Output's name, into another ItemDefinition",
    mutate: catchesInto(itemDecl("Out", itemRef("Order"), false, "part"), itemDecl("Target", itemRef("Invoice"))),
    control: catchesInto(itemDecl("Out", itemRef("Order"), false, "part"), itemDecl("Target", itemRef("Order"))),
  },
  {
    code: "data.associationItem",
    description: "a Receive Task's Data Output Association into another ItemDefinition",
    mutate: receivesInto(itemDecl("Out", itemRef("Order")), itemDecl("Target", itemRef("Invoice"))),
    control: receivesInto(itemDecl("Out", itemRef("Order")), itemDecl("Target", itemRef("Order"))),
  },
  // An expression the kernel reads no text of, refused under every profile (A1.3).
  {
    code: "expression.informal",
    description: "a gateway candidate whose condition is a tExpression, which is not executable",
    mutate: gatewayWith(informal),
    control: gatewayWith(simpleBoolean()),
  },
  {
    code: "expression.informal",
    description: "a gateway candidate whose condition is a tExpression under JUEL",
    mutate: underJuel(gatewayWith(informal)),
    control: underJuel(gatewayWith(admittedJuel)),
  },
  {
    code: "expression.resource",
    description: "a gateway candidate whose condition is a camunda:resource script",
    mutate: gatewayWith(resource),
    control: gatewayWith(simpleBoolean()),
  },
  {
    code: "expression.resource",
    description: "a gateway candidate whose condition is a camunda:resource script under JUEL",
    mutate: underJuel(gatewayWith(resource)),
    control: underJuel(gatewayWith(admittedJuel)),
  },
  // Every script site stays refused with its pre-existing code (SCRIPT-SEMANTICS-SPEC item 9).
  {
    code: "flow.condition.foreign",
    description: "a gateway candidate whose condition is an inline script",
    mutate: gatewayWith(inlineScript),
    control: gatewayWith(simpleBoolean()),
  },
  {
    code: "flow.condition.foreign",
    description: "a gateway candidate whose condition is an inline script under JUEL",
    mutate: underJuel(gatewayWith(inlineScript)),
    control: underJuel(gatewayWith(admittedJuel)),
  },
  {
    code: "expression.resource",
    description: "a gateway candidate whose condition is a resource script under JUEL",
    mutate: underJuel(gatewayWith(resourceScript)),
    control: underJuel(gatewayWith(admittedJuel)),
  },
  {
    code: "mapping.parameter.script",
    description: "a User Task input mapping whose source is an inline script expression under JUEL",
    mutate: underJuel(userTaskMapping(inlineScript)),
    control: underJuel(userTaskMapping(variable("y"))),
  },
  {
    code: "data.associationSources",
    description: "a Data Association with two sources and no transformation",
    mutate: task(activity("T", userWork(), { inputs: [mapping("x", unsourced, "dataAssociation", ["a", "b"])] })),
    control: task(activity("T", userWork(), { inputs: [mapping("x", variable("a"), "dataAssociation")] })),
  },
  {
    code: "data.associationSources",
    description: "a Data Association with no source and no transformation",
    mutate: task(activity("T", userWork(), { outputs: [mapping("x", unsourced, "dataAssociation", [])] })),
    control: task(activity("T", userWork(), { outputs: [mapping("x", variable("a"), "dataAssociation")] })),
  },
  // A loop's names take a folded association's first source, so only a plain read of one source is admitted.
  {
    code: "data.associationSources",
    description: "a Multi-Instance loop's collection association with two sources",
    mutate: folding(mapping("items", unsourced, "dataAssociation", ["items", "more"])),
    control: folding(mapping("items", variable("items"), "dataAssociation")),
  },
  {
    code: "mapping.expression",
    description: "a Multi-Instance loop's collection association with a transformation",
    mutate: folding(mapping("items", foreign(), "dataAssociation")),
    control: folding(mapping("items", variable("items"), "dataAssociation")),
  },
  // CIB-LIM-0074: CIB's strict call-parameter validation refuses an empty source, sourceExpression or target
  // (`BpmnParse.java:4124-4180`); the standards reading copies them as carried.
  {
    code: "deployment.copy.emptySource",
    description: "a Call input copy with an empty source, under CIB's deployment errors",
    mutate: copying({ inputs: [mapping("x", variable(""), "callVariable")] }, "cibDeployment"),
    control: copying({ inputs: [mapping("x", variable(""), "callVariable")] }, "bpmnValidity"),
  },
  {
    code: "deployment.copy.emptySourceExpression",
    description: "a Call output copy with an empty sourceExpression, under CIB's deployment errors",
    mutate: copying({ outputs: [mapping("x", literalValue({ kind: "string", value: "" }))] }, "cibDeployment"),
    control: copying({ outputs: [mapping("x", literalValue({ kind: "string", value: "" }))] }, "bpmnValidity"),
  },
  {
    code: "deployment.copy.emptyTarget",
    description: "a Call input copy with an empty target, under CIB's deployment errors",
    mutate: copying({ inputs: [mapping("", variable("y"), "callVariable")] }, "cibDeployment"),
    control: copying({ inputs: [mapping("y", variable("y"), "callVariable")] }, "cibDeployment"),
  },
];

refusalTests("data", rows);
