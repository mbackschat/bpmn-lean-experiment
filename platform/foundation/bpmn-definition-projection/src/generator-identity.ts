import { createHash } from "node:crypto";

export const BPMN_AUTO_LAYOUT_EFFECTIVE_GENERATOR_SHA256 = createHash("sha256")
  .update(
    "bpmn-presentation-adapter-epoch@2\n" +
      "bpmn-auto-layout@1.3.0\n" +
      "bpmn-moddle@10.3.1\n" +
      "moddle@8.2.1\n" +
      "moddle-xml@12.3.2\n" +
      "min-dash@5.1.0\n" +
      "saxen@11.2.0\n",
  )
  .digest("hex");
