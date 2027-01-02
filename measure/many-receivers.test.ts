/** Measures a Signal to many offers through the whole platform: how long it takes, and at how many nobody receives it any more. Every number is a line of its own. */
import { test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { decodeSentSignal, sentSignalPath } from "@bpmn-lean/platform-contracts";

import { withPlatform } from "../restore/restore-support.ts";
import { definitions, deploy, sentCommandsHost, startInstance } from "./sent-support.ts";

const steps = Array.from({ length: 8 }, (_, index) => `C${String(index)}`);
const offer = `${definitions("many-signals")}<bpmn:signal id="Changed" name="price list changed"/><bpmn:process id="Offer" isExecutable="true"><bpmn:startEvent id="Start"/>${
  steps.map((id) => `<bpmn:intermediateCatchEvent id="${id}"><bpmn:signalEventDefinition id="${id}S" signalRef="Changed"/></bpmn:intermediateCatchEvent>`).join("")}<bpmn:endEvent id="End"/>${
  ["Start", ...steps].map((from, index) => `<bpmn:sequenceFlow id="F${String(index)}" sourceRef="${from}" targetRef="${steps[index] ?? "End"}"/>`).join("")}</bpmn:process></bpmn:definitions>`;
const { database, temporal } = sentCommandsHost("many");

test("a Signal to many offers", { timeout: 1_500_000 }, async () => {
  await withPlatform(database, temporal(), async (platform) => {
    await deploy(platform, "offer.bpmn", offer);
    let started = 0;
    for (const count of [100, 300, 1_000, 1_001]) {
      const from = Date.now();
      const first = started;
      await Promise.all(Array.from({ length: 8 }, async () => {
        while (started < count) {
          const own = started;
          started += 1;
          await startInstance(platform, "Offer", `many ${String(own)}`);
        }
      }));
      console.log(`MEASURED ${String(count - first)} starts took ${String(Date.now() - from)} ms`);
      const sentAt = Date.now();
      for (let asked = 1; ; asked += 1) {
        const { status, body, headers } = await platform.ask("PUT", sentSignalPath(`to ${String(count)}`), { type: "application/json", content: JSON.stringify({ name: "price list changed" }) });
        const { result } = decodeSentSignal(body);
        console.log(`MEASURED a Signal to ${String(count)} offers, answer ${String(asked)} after ${String(Date.now() - sentAt)} ms: ${String(status)} ${JSON.stringify(result).slice(0, 400)}`);
        if (status !== 503 || headers.get("retry-after") === null || asked === 20) break;
        await delay(5_000);
      }
    }
  });
});
