/**
 * How deep a source nests its elements, bounded before anything recurses over them. The importer, the schema check and
 * every walk of the reader take a frame or more of the host's stack per element, so without the bound a source decides
 * whether a deployment is refused or the server fails.
 */
import { findTagEnd, skipMarkup } from "../opaque-rendering-retention.js";
import { ReadRefusal, ReadRefusalCode } from "./model.js";

/**
 * The most elements a BPMN or DMN source nests, its root one (CIB-LIM-0210). The reader holds 1,900 on Node's 984 KB main
 * thread (Node 26.14.0, 2026-12-27), and the deepest of 4,981 BPMN and DMN files of this repository, CIB Seven, Camunda
 * and the MIWG suite nests 15.
 */
const sourceDepthLimit = 200;

/**
 * Refuses a source that nests deeper than `sourceDepthLimit`, reading tags alone. The text need not be well-formed: a tag
 * that never closes ends the count, and the importer refuses such a text.
 */
export function requireDepth(xml: string): void {
  let open = 0;
  let cursor = xml.indexOf("<");
  while (cursor >= 0) {
    let next: number;
    if (xml.startsWith("<!--", cursor)) next = skipMarkup(xml, cursor, "-->");
    else if (xml.startsWith("<![CDATA[", cursor)) next = skipMarkup(xml, cursor, "]]>");
    else if (xml.startsWith("<?", cursor)) next = skipMarkup(xml, cursor, "?>");
    else {
      const end = findTagEnd(xml, cursor + 1);
      if (end === undefined) return;
      if (xml[cursor + 1] === "/") open -= 1;
      else if (xml[end - 1] !== "/") open += 1;
      else if (open === sourceDepthLimit) open += 1;
      if (open > sourceDepthLimit) {
        throw new ReadRefusal(ReadRefusalCode.SourceDepth, null, `elements nest more than ${sourceDepthLimit} levels`);
      }
      next = end + 1;
    }
    cursor = xml.indexOf("<", next);
  }
}
