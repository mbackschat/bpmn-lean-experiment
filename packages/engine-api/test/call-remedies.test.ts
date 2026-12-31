/** What a refused Call Activity is told to do instead, under the CIB profile, and that doing it deploys. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { compileDefinitionForDeployment } from "@bpmn-lean/engine-api";

import { version } from "./caller-models.ts";
import { cibProfile, deployed, limits, standardProfile, testHost } from "./support.ts";

const profile = await cibProfile();

/** The file of the Process `key` with the namespace `namespace`, whose `nodes` follow each other after each of its `starts`. */
function file(key: string, nodes: string, { starts = `<startEvent id="S"/>`, namespace = "urn:test", head = "", more = "", living = true } = {}): Uint8Array {
  const ids = (xml: string) => [...xml.matchAll(/<(?:startEvent|userTask|callActivity|endEvent) id="(\w+)"/gu)].map(([, id]) => id!);
  const all = [...ids(nodes), "E"];
  const flows = [...ids(starts).map((start) => [start, all[0]!]), ...all.slice(1).map((target, index) => [all[index]!, target])];
  return new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL"
    xmlns:camunda="http://camunda.org/schema/1.0/bpmn" ${more} id="D" targetNamespace="${namespace}">${head}
    <process id="${key}" isExecutable="true"${living ? ` camunda:historyTimeToLive="P1D"` : ""}>${starts}${nodes}<endEvent id="E"/>
    ${flows.map(([source, target], index) => `<sequenceFlow id="F${String(index)}" sourceRef="${source!}" targetRef="${target!}"/>`).join("")}</process></definitions>`);
}
const call = (extensions = "", attributes = "", called = "Check"): string =>
  `<callActivity id="Call" calledElement="${called}" ${attributes}>${extensions === "" ? "" : `<extensionElements>${extensions}</extensionElements>`}</callActivity>`;
const check = `<userTask id="T"/>`;

async function hostWith(called: Uint8Array, under = profile) {
  const host = testHost();
  await deployed(await version(host, "Check", 1, called, under));
  return host;
}
async function told(host: ReturnType<typeof testHost>, bytes: Uint8Array, under = profile): Promise<readonly [string, string]> {
  const answer = await compileDefinitionForDeployment({ host, bytes, sourceId: "s", profile: under, limits });
  if (answer.status !== "rejected") {
    const [unbound] = answer.unbound;
    assert.ok(unbound !== undefined, "it was accepted");
    return [unbound.code, unbound.evidence];
  }
  assert.equal(answer.diagnostics.length, 1, JSON.stringify(answer.diagnostics));
  return [answer.diagnostics[0].code, answer.diagnostics[0].evidence];
}

test("a Call that passes all variables is told to name each one", async () => {
  const host = await hostWith(file("Check", check));
  for (const direction of ["in", "out"]) {
    const [code, evidence] = await told(host, file("Order", call(`<camunda:${direction} variables="all"/>`)));
    assert.equal(code, "work.call.propagateAll");
    assert.match(evidence, /; `variables="all"` is not supported; name each variable that `Check` needs or returns, as in `<camunda:in source="orderId" target="orderId"\/>`, and with `<camunda:out/u);
  }
  await deployed(await version(host, "Order", 1, file("Order", call(`<camunda:in source="orderId" target="orderId"/><camunda:out source="paid" target="paid"/>`)), profile));
});

test("an expression that reads an object of the CIB engine is told to use a variable, and at a Call how the business key is passed", async () => {
  const host = await hostWith(file("Check", check));
  const [code, evidence] = await told(host, file("Order", call(`<camunda:in businessKey="#{execution.processBusinessKey}"/>`)));
  assert.equal(code, "expression.juel.engineContext");
  assert.match(evidence, /; `execution`, `task`, `externalTask` and `authenticatedUserId` are objects of CIB Seven that this engine does not have; use a variable that holds the value\. To pass a business key, start the instance with the key in a variable too, such as `orderId`, and write `<camunda:in businessKey="\$\{orderId\}"\/>`\.$/u);
  await deployed(await version(host, "Order", 1, file("Order", call("<camunda:in businessKey=\"${orderId}\"/>")), profile));
  const [, task] = await told(host, file("Order", `<userTask id="U" camunda:assignee="\${task.id}"/>`));
  assert.match(task, /use a variable that holds the value\.$/u);
});

test("a Call of a process that only a Message starts is told to add a Start Event to that process", async () => {
  const message = `<startEvent id="Ordered"><messageEventDefinition messageRef="M"/></startEvent>`;
  const head = `<message id="M" name="ordered"/>`;
  const host = await hostWith(file("Check", check, { starts: message, head }));
  const order = file("Order", call());
  const [code, evidence] = await told(host, order);
  assert.equal(code, "work.call.calledWithoutNoneStart");
  assert.match(evidence, /; `Check` has no Start Event without a trigger, and a Call begins there; add one to `Check` beside the others, deploy `Check` if it has a file of its own, then deploy this file again\.$/u);
  await deployed(await version(host, "Check", 2, file("Check", check, { starts: `${message}<startEvent id="Called"/>`, head }), profile));
  await deployed(await version(host, "Order", 1, order, profile));
});

test("a Call that finds the process in another namespace is told both ways that work", async () => {
  const host = await hostWith(file("Check", check, { living: false }), standardProfile);
  const [code, evidence] = await told(host, file("Order", call(), { namespace: "urn:other", living: false }), standardProfile);
  assert.equal(code, "host.call.namespace");
  assert.equal(evidence, "The newest process `Check` (version 1) is in the namespace urn:test; `Order` calls the one in the namespace urn:other. " +
    "To call this one, add `xmlns:called=\"urn:test\"` to the `definitions` of the file and write `calledElement=\"called:Check\"`, or give both files the same `targetNamespace` and deploy `Check` first.");
  await deployed(await version(host, "Order", 1, file("Order", call("", "", "called:Check"), { namespace: "urn:other", more: `xmlns:called="urn:test"`, living: false }), standardProfile));
  await deployed(await version(host, "Order", 2, file("Order", call(), { living: false }), standardProfile));
});
