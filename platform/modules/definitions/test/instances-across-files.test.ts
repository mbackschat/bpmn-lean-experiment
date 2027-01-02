/** What an instance does in the process of another file that its version calls: decisions, Signals and tasks, over the real gateway and the engine in process. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { BpmnProcessWorkGateway } from "@bpmn-lean/platform-engine-gateway";

import { decisionPlatform, ruleProcess, text } from "./support/decision-file-platform.ts";

const file = (id: string, body: string, order: readonly string[]) => {
  const ids = ["S", ...order, "E"];
  return text(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
    <signal id="Go" name="go"/><process id="${id}" isExecutable="true"><startEvent id="S"/>${body}<endEvent id="E"/>
    ${ids.slice(1).map((to, index) => `<sequenceFlow id="F${String(index)}" sourceRef="${ids[index]!}" targetRef="${to}"/>`).join("")}</process></definitions>`);
};
const call = (called: string) => `<callActivity id="Call" calledElement="${called}"/>`;
const rule = `<businessRuleTask id="Rate" camunda:decisionRef="rate" camunda:mapDecisionResult="singleEntry" camunda:resultVariable="rating"/>`;
const task = `<userTask id="Look" camunda:candidateGroups="reviewers"/>`;
const signal = `<signalEventDefinition id="Definition" signalRef="Go"/>`;

function platform() {
  const { deploy, starts, host } = decisionPlatform();
  const work = new BpmnProcessWorkGateway(host);
  return {
    deploy,
    start: async (processId: string) => {
      const started = await starts.start({ processId, version: 1, startId: "one" }, { initialVariables: [] });
      assert.ok(started.status === "started", JSON.stringify(started));
      return started.instance.processInstanceId;
    },
    openTasks: async (processInstanceId: string) => {
      const read = await work.observeOpenWork({ locator: work.canonicalLocator(processInstanceId), hostingProcessInstanceId: processInstanceId });
      return read.status === "open" ? read.openUserTasks.map(({ id, calledProcess }) => [id.elementId, calledProcess?.processId]) : read.status;
    },
  };
}

test("a caller decides by its own table and then calls the other file's process, and a table that the called file needs is refused with what to do", async () => {
  const { deploy, start, openTasks } = platform();
  assert.equal((await deploy(file("Plain", task, ["Look"]), [])).status, "deployed");
  assert.equal((await deploy(file("Mixed", rule + call("Plain"), ["Rate", "Call"]))).status, "deployed");
  assert.deepEqual(await openTasks(await start("Mixed")), [["Look", "Plain"]]);

  assert.equal((await deploy(ruleProcess("Check"))).status, "deployed");
  const refused = await deploy(file("Order", call("Check"), ["Call"]), []);
  assert.ok(refused.status === "rejected", refused.status);
  assert.deepEqual(refused.diagnostics.map(({ code, evidence }) => [code, evidence]), [["work.rule.acrossDeployments",
    "`Order` calls `Check` version 1. The Business Rule Task R in the file of `Check` needs a decision table, and the engine cannot use one that was deployed with another file than `Order`. " +
    "Put `Order` and `Check` into one BPMN file and deploy it with the DMN files."]]);
});

test("a Signal thrown in a called process of one file reaches an instance that waits in a called process of another", async () => {
  const { deploy, start, openTasks } = platform();
  assert.equal((await deploy(file("Waits", `<intermediateCatchEvent id="Wait">${signal}</intermediateCatchEvent>${task}`, ["Wait", "Look"]), [])).status, "deployed");
  assert.equal((await deploy(file("Throws", `<intermediateThrowEvent id="Throw">${signal}</intermediateThrowEvent>`, ["Throw"]), [])).status, "deployed");
  assert.equal((await deploy(file("CallsWaits", call("Waits"), ["Call"]), [])).status, "deployed");
  assert.equal((await deploy(file("CallsThrows", call("Throws"), ["Call"]), [])).status, "deployed");
  const waiting = await start("CallsWaits");
  assert.deepEqual(await openTasks(waiting), []);
  assert.equal(await openTasks(await start("CallsThrows")), "closed");
  assert.deepEqual(await openTasks(waiting), [["Look", "Waits"]]);
});
