/**
 * Refusal tests of `admission/decision.ts` (PC-AUTO-07, DECISION-SEMANTICS-SPEC "Refusal codes"): the Business Rule
 * Task a decision admits and the DMN resources, decisions and decision tables the program carries. Every form outside
 * the subset reaches its stable code; each control is the same construct in its admitted form.
 */
import {
  activity, append, computed, conditionOn, definitionRef, end, flow, juel, mapping, refusalTests, ruleWork, start, task, text, userWork, variable,
  withFlows, withOptions, withOrigin,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";
import {
  any, between, cmp, decision, eq, grades, input, lit, not, output, resource, rule, ruleProgram, table, tests,
} from "./decision-support.ts";

const withRule = (work: Json, resources: Json[] = [resource([grades("d", "unique")])]) =>
  (_program: Json): Json => ruleProgram(work, resources);
const admitted = withRule({});
/** The admitted decision task with envelope `env`. */
const withEnvelope = (env: Json) => (_program: Json): Json => ruleProgram({}, [resource([grades("d", "unique")])], env);
/** A program carrying the one decision `d` with `logic`. */
const withLogic = (logic: Json) => withRule({}, [resource([decision("d", logic)])]);
/** The decision task writing `grade` from a table whose only output has no name. */
const nameless = (work: Json) =>
  withRule({ resultVariable: "grade", ...work }, [resource([decision("d", table("unique", [input("score")], [output(null)], []))])]);
const oneRule = (inputs: Json[], outputs: Json[], entries: Array<Json | string>, results: Array<Json | string>, hitPolicy = "unique") =>
  withLogic(table(hitPolicy, inputs, outputs, [rule("r1", entries, results)]));
const integerTest = (entry: Json | string) => oneRule([input("score")], [output("grade")], [entry], [lit.str("x")]);
/** One rule whose entry tests the `date` input `due`. */
const dateTest = (entry: Json | string) => oneRule([input("due", "date")], [output("grade")], [entry], [lit.str("x")]);
const limit = tests({ compare: { operator: "lt", bound: lit.at("2026-01-01T00:00:00.5") } });
const stringOutput = (value: Json | string, typeRef: Json | string | null = "string") =>
  oneRule([input("score")], [output("grade", typeRef)], [any], [value]);
const foreignText = (text: string, language: string | null = null): Json => ({ foreign: { value: { language, text } } });

/**
 * CIB binds `decisionResult` only as a transient local of a decision task's execution (`DecisionEvaluationUtil.java:82`);
 * the kernel carries no such binding, so a JUEL read of the name is refused wherever it stands.
 */
const juelReads = (name: string): Json => juel({ identifier: { name } });
const underJuel = (program: Json): Json => withOptions(program, { evaluator: "juel" });
const outputReads = (name: string) => (program: Json): Json =>
  underJuel(task(activity("T", userWork(), { outputs: [mapping("copy", juelReads(name))] }))(program));
/** `T`'s flow `f2` conditioned on `name`, beside an unconditioned flow `fs`, as a conditioned flow from an Activity has a sibling. */
const conditionReads = (name: string) => (program: Json): Json =>
  underJuel(conditionOn(withFlows(program, flow("fs", "T", "E")), "f2", juelReads(name)));

/**
 * The admitted decision task with a carried process `Called`, `CS -> CT -> CE`, whose element `CT` is a decision task
 * too: a copy of deployment 2 (`CT@2`) when `copied`, else the root's own document's (`CT`).
 */
const inCalled = (copied: boolean) => (program: Json): Json => {
  const suffix = copied ? "@2" : "";
  const copy = (element: Json, sourceId: string): Json => (copied ? withOrigin(element, { definition: null, sourceId }) : element);
  return {
    ...withFlows(append(admitted(program), copy(start(`CS${suffix}`), "CS"),
      copy(activity(`CT${suffix}`, ruleWork(), { incoming: [], outgoing: [] }), "CT"), copy(end(`CE${suffix}`), "CE")),
    flow(`cs${suffix}`, `CS${suffix}`, `CT${suffix}`), flow(`ce${suffix}`, `CT${suffix}`, `CE${suffix}`)),
    processes: [{ definition: definitionRef("Called", { deployment: copied ? 2 : null }),
      children: [`CS${suffix}`, `CT${suffix}`, `CE${suffix}`], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  };
};

const rows: Row[] = [
  { code: "expression.juel.decisionResult", description: "an output parameter reading decisionResult",
    mutate: outputReads("decisionResult"), control: outputReads("grade") },
  { code: "expression.juel.decisionResult", description: "a Sequence Flow condition reading decisionResult",
    mutate: conditionReads("decisionResult"), control: conditionReads("grade") },
  { code: "work.rule", description: "a Business Rule Task under a profile without decision tables (CIB-EXT-0032)",
    mutate: (program) => withOptions(admitted(program), { businessRuleTask: "refused" }), control: admitted },
  { code: "work.rule.dataAssociation", description: "a Data Input Association on a decision task",
    mutate: withEnvelope({ inputs: [mapping("score", variable("s"), "dataAssociation")] }),
    control: withEnvelope({ inputs: [mapping("score", variable("s"))] }) },
  { code: "work.rule.dataAssociation", description: "a Data Output Association on a decision task",
    mutate: withEnvelope({ outputs: [mapping("copy", variable("grade"), "dataAssociation")] }),
    control: withEnvelope({ outputs: [mapping("copy", variable("grade"))] }) },
  { code: "work.rule.decisionExpression", description: "a decisionRef given by an expression",
    mutate: withRule({ decision: computed(variable("key")) }), control: admitted },
  { code: "work.rule.binding", description: "a decisionRef bound by version",
    mutate: withRule({ binding: { version: { value: text("1") } } }), control: withRule({ binding: "deployment" }) },
  { code: "work.rule.binding", description: "a decisionRef bound by version tag",
    mutate: withRule({ binding: { versionTag: { value: text("spring") } } }), control: admitted },
  { code: "work.rule.decisionMissing", description: "a decisionRef bound by deployment that no carried resource declares",
    mutate: withRule({ binding: "deployment" }, []), control: withRule({ binding: "deployment" }) },
  { code: "work.rule.tenant", description: "a decisionRef with a tenant", mutate: withRule({ tenant: { literal: { value: "t" } } }), control: admitted },
  { code: "work.rule.decisionMissing", description: "a decisionRef no carried resource declares", mutate: withRule({}, []), control: admitted },
  { code: "work.rule.acrossDeployments", description: "a decision task in a copy of another deployment's process",
    mutate: inCalled(true), control: inCalled(false) },
  { code: "work.rule.resultVariable", description: "a result variable named decisionResult",
    mutate: withRule({ resultVariable: "decisionResult" }), control: withRule({ resultVariable: "grade" }) },
  { code: "work.rule.outputName", description: "a map of a nameless output",
    mutate: nameless({ resultMapping: "singleResult" }), control: nameless({ resultMapping: "singleEntry" }) },
  { code: "work.rule.outputName", description: "a list of maps of a nameless output",
    mutate: nameless({ resultMapping: "resultList" }), control: nameless({ resultMapping: "collectEntries" }) },
  { code: "work.rule.outputName", description: "a map of a nameless output into a variable",
    mutate: nameless({ resultMapping: "singleResult" }), control: nameless({ resultMapping: "singleResult", resultVariable: null }) },
  { code: "process.definition.binding", description: "a DMN resource bound to a tenant",
    mutate: withRule({}, [resource([grades("d", "unique")], { tenant: "t" })]),
    control: withRule({}, [resource([grades("d", "unique")], { tenant: null })]) },
  { code: "decision.namespace", description: "a DMN 1.1 resource",
    mutate: withRule({}, [resource([grades("d", "unique")], { namespace: "http://www.omg.org/spec/DMN/20151101/dmn.xsd" })]), control: admitted },
  { code: "decision.expressionLanguage", description: "a resource whose expression language is JUEL",
    mutate: withRule({}, [resource([grades("d", "unique")], { expressionLanguage: "juel" })]),
    control: withRule({}, [resource([grades("d", "unique")], { expressionLanguage: "https://www.omg.org/spec/DMN/20191111/FEEL/" })]) },
  { code: "decision.duplicateId", description: "one decision id in two carried resources",
    mutate: withRule({}, [resource([grades("d", "unique")]), resource([grades("d", "first")])]),
    control: withRule({}, [resource([grades("d", "unique")]), resource([grades("e", "first")])]) },
  { code: "decision.logic", description: "a decision without a table or a literal expression",
    mutate: withRule({}, [resource([decision("d", { foreign: { element: "none" } })])]), control: admitted },
  { code: "decision.literalExpression", description: "a literal-expression decision",
    mutate: withRule({}, [resource([decision("d", { literalExpression: { value: {
      variable: { name: "grade", typeRef: "string" }, language: null, text: "\"A\"" } } })])]),
    control: admitted },
  { code: "decision.requirements", description: "a decision with an information requirement",
    mutate: withRule({}, [resource([{ ...grades("d", "unique"), requires: ["e"] }])]), control: admitted },
  { code: "decision.hitPolicy", description: "a PRIORITY table", mutate: withLogic(table("priority", [input("score")], [output("grade")], [])),
    control: withLogic(table("unique", [input("score")], [output("grade")], [])) },
  { code: "decision.hitPolicy", description: "an OUTPUT ORDER table", mutate: withLogic(table("outputOrder", [input("score")], [output("grade")], [])) },
  { code: "decision.hitPolicy", description: "a COLLECT table with an aggregator",
    mutate: withLogic(table("collect", [input("score")], [output("grade", "integer")], [], "sum")),
    control: withLogic(table("collect", [input("score")], [output("grade", "integer")], [])) },
  { code: "decision.inputExpression", description: "an input expression other than a bare name",
    mutate: withLogic(table("unique", [{ expression: foreignText("score + 1"), typeRef: "integer" }], [output("grade")], [])) },
  { code: "decision.inputType", description: "an input without a typeRef",
    mutate: withLogic(table("unique", [input("score", null)], [output("grade")], [])) },
  { code: "decision.typeRef", description: "an input typeRef spelled Integer",
    mutate: withLogic(table("unique", [input("score", { foreign: { name: "Integer" } })], [output("grade")], [])) },
  { code: "decision.typeRef", description: "an output typeRef double",
    mutate: withLogic(table("unique", [input("score")], [output("grade", { foreign: { name: "double" } })], [])) },
  ...(["2026-01-01T00:00:00Z", "2026-01-01T00:00:00+01:00", "2026-02-29T00:00:00", "2026-01-01T24:00:00", "2026-01-01T00:00:00.0001",
    "0000-01-01T00:00:00", "2026-01-01t00:00:00", "2026-01-01", "2026-01-01T00:00", "2026-01-01T00:00:00@Europe/Berlin", "soon", ""]).flatMap((text): Row[] => [
    { code: "decision.date", description: `a test ${JSON.stringify(text)} of a date input`, mutate: dateTest(tests(eq(lit.at(text)))), control: dateTest(limit) },
    { code: "decision.date", description: `a bound ${JSON.stringify(text)} of a date input`,
      mutate: dateTest(tests({ compare: { operator: "lt", bound: lit.at(text) } })), control: dateTest(limit) },
    { code: "decision.date", description: `the high end ${JSON.stringify(text)} of an interval of a date input`,
      mutate: dateTest(not({ interval: { value: { low: lit.at("2026-01-01T00:00:00"), lowClosed: true, high: lit.at(text), highClosed: true } } })),
      control: dateTest(limit) },
  ]),
  ...([lit.str("2026-01-01T00:00:00"), lit.num(5), lit.bool(true)]).map((literal): Row => (
    { code: "decision.testKind", description: `a test ${JSON.stringify(literal)} of a date input`, mutate: dateTest(tests(eq(literal))),
      control: dateTest(tests(eq(lit.null))) })),
  { code: "decision.testKind", description: "a number bound of a date input", mutate: dateTest(tests(cmp("lt", 5))), control: dateTest(limit) },
  ...["string", "integer", "long", "double", "boolean"].map((typeRef): Row => (
    { code: "decision.testKind", description: `a date test of a ${typeRef} input`,
      mutate: oneRule([input("x", typeRef)], [output("grade")], [limit], [lit.str("x")]), control: dateTest(limit) })),
  ...(["2026-01-01T00:00:00", "2026-01-01T00:00:00.500", "2026-01-01T00:00:00z", "2026-01-01t00:00:00Z", "2026-01-01T00:00:00+18:01", "2026-01-01T00:00:00+19:00",
    "2026-02-29T00:00:00Z", "2026-01-01T00:00:00.0001Z", "0001-01-01T00:00:00+01:00", "9999-12-31T23:59:59-01:00", "2026-01-01"]).map((text): Row => (
    { code: "decision.date", description: `an output ${JSON.stringify(text)} under date`, mutate: stringOutput(lit.at(text), "date"),
      control: stringOutput(lit.at("2026-01-01T00:00:00.500+01:00"), "date") })),
  ...([lit.str("2026-01-01T00:00:00"), lit.str("2026-01-01T00:00:00Z"), lit.num(5), lit.bool(true)]).map((literal): Row => (
    { code: "decision.date", description: `an output ${JSON.stringify(literal)} under date`, mutate: stringOutput(literal, "date"),
      control: stringOutput(lit.null, "date") })),
  ...["string", "integer", "long", "double", "boolean", null].map((typeRef): Row => (
    { code: "decision.date", description: `a date output under ${typeRef ?? "no type"}`, mutate: stringOutput(lit.at("2026-01-01T00:00:00Z"), typeRef),
      control: stringOutput(lit.at("2026-01-01T00:00:00Z"), "date") })),
  { code: "decision.outputName", description: "a nameless output beside another",
    mutate: withLogic(table("unique", [input("score")], [output("grade"), output(null)], [])),
    control: withLogic(table("unique", [input("score")], [output(null)], [])) },
  { code: "decision.outputName", description: "two outputs of one name",
    mutate: withLogic(table("unique", [input("score")], [output("grade"), output("grade")], [])),
    control: withLogic(table("unique", [input("score")], [output("grade"), output("label")], [])) },
  { code: "decision.feel", description: "an input entry outside the grammar", mutate: integerTest(foreignText("date(\"2020-01-01\")")),
    control: integerTest(tests(cmp("lt", 5))) },
  { code: "decision.feel", description: "an input entry with an element-level language", mutate: integerTest(foreignText("< 5", "juel")) },
  { code: "decision.feel", description: "an output entry outside the grammar", mutate: stringOutput(foreignText("\"a\" + \"b\"")),
    control: stringOutput(lit.str("ab")) },
  { code: "decision.testKind", description: "a String literal test of an Integer input", mutate: integerTest(tests(eq(lit.str("5")))),
    control: integerTest(tests(eq(lit.null))) },
  { code: "decision.testKind", description: "a comparison of a String input",
    mutate: oneRule([input("channel", "string")], [output("grade")], [tests(cmp("lt", 5))], [lit.str("x")]),
    control: oneRule([input("channel", "string")], [output("grade")], [tests(eq(lit.str("web")))], [lit.str("x")]) },
  { code: "decision.testKind", description: "a comparison bounded by a String", mutate: integerTest(tests({ compare: { operator: "lt", bound: lit.str("5") } })),
    control: integerTest(tests(cmp("lt", 5))) },
  { code: "decision.testKind", description: "a number test of a Boolean input",
    mutate: oneRule([input("vip", "boolean")], [output("grade")], [tests(eq(lit.num(1)))], [lit.str("x")]),
    control: oneRule([input("vip", "boolean")], [output("grade")], [tests(eq(lit.bool(true)))], [lit.str("x")]) },
  { code: "decision.number", description: "a number literal with sixteen significant digits",
    mutate: integerTest(tests(eq(lit.num("1234567890123456")))), control: integerTest(tests(eq(lit.num("123456789012345")))) },
  { code: "decision.number", description: "a number literal with ten fraction digits",
    mutate: integerTest(tests(between(0, true, 1, true), eq(lit.num(1, 10)))), control: integerTest(tests(eq(lit.num(1, 9)))) },
  { code: "decision.number", description: "a decimal output", mutate: stringOutput(lit.num(15, 1), "integer"), control: stringOutput(lit.num(15), "integer") },
  { code: "decision.number", description: "a number output without a typeRef", mutate: stringOutput(lit.num(1), null),
    control: stringOutput(lit.str("1"), null) },
  { code: "decision.number", description: "a number output under boolean", mutate: stringOutput(lit.num(1), "boolean"),
    control: stringOutput(lit.bool(true), "boolean") },
  { code: "decision.number", description: "an integer output beyond int", mutate: stringOutput(lit.num(2147483648), "integer"),
    control: stringOutput(lit.num(2147483647), "integer") },
  { code: "decision.number", description: "an integer output below int", mutate: stringOutput(lit.num(-2147483649), "integer"),
    control: stringOutput(lit.num(-2147483648), "integer") },
  ...["double", "long"].flatMap((typeRef): Row[] => [
    { code: "decision.testKind", description: `a String literal test of a ${typeRef} input`,
      mutate: oneRule([input("x", typeRef)], [output("grade")], [tests(eq(lit.str("5")))], [lit.str("x")]),
      control: oneRule([input("x", typeRef)], [output("grade")], [tests(eq(lit.num(5)), eq(lit.num(25, 1)), eq(lit.null))], [lit.str("x")]) },
    { code: "decision.testKind", description: `a Boolean literal test of a ${typeRef} input`,
      mutate: oneRule([input("x", typeRef)], [output("grade")], [tests(eq(lit.bool(true)))], [lit.str("x")]) },
    { code: "decision.number", description: `a sixteen-digit test of a ${typeRef} input`,
      mutate: oneRule([input("x", typeRef)], [output("grade")], [tests(eq(lit.num("9007199254740991")))], [lit.str("x")]) },
  ]),
  { code: "decision.number", description: "a long output with a fraction", mutate: stringOutput(lit.num(25, 1), "long"),
    control: stringOutput(lit.num(25), "long") },
  { code: "decision.number", description: "a long output beyond the portable range", mutate: stringOutput(lit.num("10000000000000000"), "long"),
    control: stringOutput(lit.num("9007199254740991"), "long") },
  { code: "decision.number", description: "a long text output beyond the portable range", mutate: stringOutput(lit.str("9007199254740992"), "long"),
    control: stringOutput(lit.str("-9007199254740991"), "long") },
  ...["integer", "long"].map((typeRef): Row => (
    { code: "decision.number", description: `a text output under ${typeRef} with a digit beyond ASCII, which Java reads`,
      mutate: stringOutput(lit.str("٧"), typeRef), control: stringOutput(lit.str("seven"), typeRef) })),
  { code: "decision.outputText", description: "a text output under boolean with a letter beyond ASCII, which Java folds",
    mutate: stringOutput(lit.str("falſe"), "boolean"), control: stringOutput(lit.str("False"), "boolean") },
  { code: "decision.number", description: "a double output of sixteen digits", mutate: stringOutput(lit.num("1234567890123456", 1), "double"),
    control: stringOutput(lit.num("123456789012345", 1), "double") },
  { code: "decision.number", description: "a double text output that is a negative zero", mutate: stringOutput(lit.str("-0.0"), "double"),
    control: stringOutput(lit.str("0.0"), "double") },
  { code: "decision.textTooLong", description: "a double text output of more digits than are computed with",
    mutate: stringOutput(lit.str("1".repeat(4097)), "double"), control: stringOutput(lit.str("1".repeat(4096)), "double") },
  { code: "decision.textTooLong", description: "a String output over textBytes",
    mutate: stringOutput(lit.str("x".repeat(8193))), control: stringOutput(lit.str("x".repeat(8192))) },
  { code: "decision.textTooLong", description: "an untyped String output over textBytes",
    mutate: stringOutput(lit.str("é".repeat(4097)), null), control: stringOutput(lit.str("é".repeat(4096)), null) },
  { code: "decision.blankOutput", description: "a blank output entry", mutate: stringOutput("blank") },
  { code: "decision.schema", description: "a rule with fewer input entries than inputs",
    mutate: oneRule([input("score"), input("channel", "string")], [output("grade")], [any], [lit.str("x")]),
    control: oneRule([input("score"), input("channel", "string")], [output("grade")], [any, any], [lit.str("x")]) },
  { code: "decision.schema", description: "a rule with more output entries than outputs",
    mutate: oneRule([input("score")], [output("grade")], [any], [lit.str("x"), lit.str("y")]) },
];

refusalTests("decision", rows);
