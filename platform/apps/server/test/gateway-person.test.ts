/** Whom the headers of the web server in front name: one person, or nobody. Each row is one case of what may arrive. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { GatewaySettings } from "../src/gateway-settings.ts";

const { GatewayGroupsFormat } = await import(new URL("../dist/gateway-settings.js", import.meta.url).href) as typeof import("../src/gateway-settings.ts");
const { SignInFault, readGatewayPerson } = await import(new URL("../dist/gateway-person.js", import.meta.url).href) as typeof import("../src/gateway-person.ts");

const [secret, nextSecret] = ["first-secret-0123456789-abcdefghijk", "second-secret-0123456789-abcdefghij"];
const settings: GatewaySettings = {
  secrets: [secret, nextSecret], groupsFormat: GatewayGroupsFormat.Json,
  personHeader: "Bpmn-Gateway-Person", groupsHeader: "Bpmn-Gateway-Groups", signOutUrl: null,
};

/** As Node hands a header's bytes on: one character for each byte. */
const sent = (text: string): string => Buffer.from(text, "utf8").toString("latin1");
const whole = [["Host", "x"], ["Bpmn-Gateway-Secret", secret], ["Bpmn-Gateway-Person", "Anna"], ["Bpmn-Gateway-Groups", '["reviewers"]']] as const;
type Lines = readonly (readonly [string, string])[];

/** The headers of a believable request without `name`, and with `values` under it instead. */
const withOnly = (name: string, ...values: readonly string[]): Lines =>
  [...whole.filter(([each]) => each.toLowerCase() !== name.toLowerCase()), ...values.map((value) => [name, value] as const)];
const read = (lines: Lines, changed: Partial<GatewaySettings> = {}) => readGatewayPerson({ ...settings, ...changed }, lines.flat());

const [Person, Groups, Secret] = ["Bpmn-Gateway-Person", "Bpmn-Gateway-Groups", "Bpmn-Gateway-Secret"] as const;

for (const [name, lines, actor] of [
  ["a person with a group", whole, { id: "Anna", groups: ["reviewers"] }],
  ["the second secret, while it takes the place of the first", withOnly(Secret, nextSecret), { id: "Anna", groups: ["reviewers"] }],
  ["header names in other letter case", whole.map(([each, value]) => [each.toUpperCase(), value] as const), { id: "Anna", groups: ["reviewers"] }],
  ["a name beyond ASCII", withOnly(Person, sent("Jürgen Müller 王")), { id: "Jürgen Müller 王", groups: ["reviewers"] }],
  ["a name with a comma", withOnly(Person, "Doe, Anna"), { id: "Doe, Anna", groups: ["reviewers"] }],
  ["a name of 255 bytes", withOnly(Person, "a".repeat(255)), { id: "a".repeat(255), groups: ["reviewers"] }],
  ["a list without a group", withOnly(Groups, "[]"), { id: "Anna", groups: [] }],
  ["an empty groups header, as from a gateway that names groups and found none", withOnly(Groups, ""), { id: "Anna", groups: [] }],
  ["a group twice, which counts once", withOnly(Groups, '["b","a","b"]'), { id: "Anna", groups: ["b", "a"] }],
  ["groups in other letter case, which are others", withOnly(Groups, '["Reviewers","reviewers"]'), { id: "Anna", groups: ["Reviewers", "reviewers"] }],
  ["a group beyond ASCII and with a comma", withOnly(Groups, sent('["Prüfer, Süd"]')), { id: "Anna", groups: ["Prüfer, Süd"] }],
] as const) {
  test(`believes ${name}`, () => { assert.deepEqual(read(lines), { actor }); });
}

for (const [name, lines, fault] of [
  ["no header at all", [], "Secret"],
  ["no secret", withOnly(Secret), "Secret"],
  ["an empty secret", withOnly(Secret, ""), "Secret"],
  ["a wrong secret", withOnly(Secret, `${secret}x`), "Secret"],
  ["half of a secret", withOnly(Secret, secret.slice(0, 16)), "Secret"],
  ["both secrets in one header", withOnly(Secret, `${secret}, ${nextSecret}`), "Secret"],
  ["no person", withOnly(Person), "Person"],
  ["an empty person", withOnly(Person, ""), "Person"],
  ["a person of spaces", withOnly(Person, sent("\u00a0 \u2003")), "Person"],
  ["a person of 256 bytes", withOnly(Person, "a".repeat(256)), "Person"],
  ["a person of 128 characters that are 256 bytes", withOnly(Person, sent("ü".repeat(128))), "Person"],
  ["a person in another encoding than UTF-8", withOnly(Person, "J\u00fcrgen"), "Person"],
  ["a person with a control character", withOnly(Person, "Anna\tB"), "Person"],
  ["a person with a control character beyond ASCII", withOnly(Person, sent("Anna\u0085B")), "Person"],
  ["the person of older histories without a sign-in", withOnly(Person, "demo-user"), "Person"],
  ["the kernel's sign for everybody as the person", withOnly(Person, "*"), "Person"],
  ["no groups", withOnly(Groups), "Groups"],
  ["groups that are spaces beyond ASCII", withOnly(Groups, sent("\u00a0")), "Groups"],
  ["groups that are no JSON", withOnly(Groups, "reviewers"), "Groups"],
  ["groups with something behind the list", withOnly(Groups, '["reviewers"] x'), "Groups"],
  ["groups as a JSON object", withOnly(Groups, '{"reviewers":true}'), "Groups"],
  ["a group that is a number", withOnly(Groups, '["reviewers",1]'), "Groups"],
  ["a list with an empty group", withOnly(Groups, '["reviewers",""]'), "Groups"],
  ["a group of 256 bytes", withOnly(Groups, JSON.stringify(["a".repeat(256)])), "Groups"],
  ["a group with a control character", withOnly(Groups, '["a\\u0000b"]'), "Groups"],
  ["a group that is half a character", withOnly(Groups, '["\\ud800"]'), "Groups"],
  ["the kernel's sign for everybody as a group", withOnly(Groups, '["*"]'), "Groups"],
  ["groups in another encoding than UTF-8", withOnly(Groups, '["Pr\u00fcfer"]'), "Groups"],
  ["the secret twice", withOnly(Secret, secret, secret), "Twice"],
  ["the person twice", withOnly(Person, "Anna", "Bob"), "Twice"],
  ["the same person twice", withOnly(Person, "Anna", "Anna"), "Twice"],
  ["the person twice in other letter case", [...whole, ["bpmn-gateway-person", "Bob"]], "Twice"],
  ["the person twice without the secret", [["Bpmn-Gateway-Person", "Anna"], ["Bpmn-Gateway-Person", "Bob"]], "Secret"],
  ["the groups twice", withOnly(Groups, '["reviewers"]', '["operators"]'), "Twice"],
] as const) {
  test(`refuses ${name}`, () => { assert.deepEqual(read(lines), { fault: SignInFault[fault] }); });
}

for (const [value, groups] of [
  ["reviewers", ["reviewers"]],
  [" reviewers ,  operators,reviewers ", ["reviewers", "operators"]],
  ["reviewers,,operators,", ["reviewers", "operators"]],
  [",", []],
  ['["reviewers"]', ['["reviewers"]']],
  ["a;b|c", ["a;b|c"]],
  [`${"a".repeat(256)}`, null],
  ["reviewers,*", null],
  ["", []],
] as const) {
  test(`reads the groups ${JSON.stringify(value.slice(0, 40))} between commas as ${groups === null ? "nobody's" : JSON.stringify(groups)}`, () => {
    assert.deepEqual(read(withOnly(Groups, value), { groupsFormat: GatewayGroupsFormat.Comma }), groups === null ? { fault: SignInFault.Groups } : { actor: { id: "Anna", groups } });
  });
}

test("reads each separator alone", () => {
  for (const separator of [GatewayGroupsFormat.Comma, GatewayGroupsFormat.Semicolon, GatewayGroupsFormat.Bar]) {
    assert.deepEqual(read(withOnly(Groups, `a b${separator} c`), { groupsFormat: separator }), { actor: { id: "Anna", groups: ["a b", "c"] } });
  }
});

test("with other header names the usual ones name nobody", () => {
  const renamed = { personHeader: "X-Forwarded-User", groupsHeader: "X-Forwarded-Groups" };
  assert.deepEqual(read(whole, renamed), { fault: SignInFault.Person });
  const lines: Lines = [...whole, ["x-forwarded-user", "Bob"], ["X-Forwarded-Groups", "[]"]];
  assert.deepEqual(read(lines, renamed), { actor: { id: "Bob", groups: [] } });
});
