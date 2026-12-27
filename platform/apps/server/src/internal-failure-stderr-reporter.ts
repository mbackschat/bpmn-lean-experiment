import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import { writeFailureLine, writeToStderr } from "@bpmn-lean/platform-failure-log";

/** Reports each internal failure as one JSON line on stderr, where the container runtime collects it. */
export function createStderrInternalFailureReporter(
  writeLine: (line: string) => void = writeToStderr,
): InternalFailureReporter {
  return ({ route, method, path, error }) => {
    writeFailureLine({ event: "internalFailure", route, method, path }, error, writeLine);
  };
}
