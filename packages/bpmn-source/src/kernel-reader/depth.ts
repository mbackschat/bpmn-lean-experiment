/**
 * How deep a source nests its elements, bounded before anything recurses over them. The importer, the schema check and
 * every walk of the reader take a frame or more of the host's stack per element, so without the bound a source decides
 * whether a deployment is refused or the server fails.
 */
import { tagsOf } from "../opaque-rendering-retention.js";
import { ReadRefusal, ReadRefusalCode } from "./model.js";

/**
 * The most elements a BPMN or DMN source nests, its root one (CIB-LIM-0210). The reader holds 1,900 on Node's 984 KB main
 * thread (Node 26.14.0, 2026-12-27), and the deepest of 4,981 BPMN and DMN files of this repository, CIB Seven, Camunda
 * and the MIWG suite nests 15.
 */
const sourceDepthLimit = 200;

/**
 * Refuses a source that nests deeper than `sourceDepthLimit`, reading tags alone, and one with a tag that never closes, since
 * the levels behind it are not counted. The importer cannot be left to refuse that one: it reads on behind `<!x '>`, without a
 * warning (bpmn-moddle 10.3.1 with saxen 11.2.0).
 */
export function requireDepth(xml: string): void {
  let open = 0;
  for (const { start, end } of tagsOf(xml)) {
    if (end === null) throw new ReadRefusal(ReadRefusalCode.ParserFailure, null, "a tag or declaration never closes");
    if (xml[start + 1] === "/") open -= 1;
    else if (xml[end - 1] !== "/") open += 1;
    else if (open === sourceDepthLimit) open += 1;
    if (open > sourceDepthLimit) {
      throw new ReadRefusal(ReadRefusalCode.SourceDepth, null, `elements nest more than ${sourceDepthLimit} levels`);
    }
  }
}
