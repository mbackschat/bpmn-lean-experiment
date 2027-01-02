/** Whether a source offset lies inside a User Task's standard BPMN `rendering`, whose content is opaque to execution. */
const bpmnNamespace = "http://www.omg.org/spec/BPMN/20100524/MODEL";

type OpenElement = Readonly<{
  localName: string;
  namespaceUri: string | undefined;
  namespaces: ReadonlyMap<string, string>;
  insideRendering: boolean;
}>;

export function isSourceOffsetInsideBpmnUserTaskRendering(
  xml: string,
  offset: number,
): boolean {
  const stack: OpenElement[] = [];
  let cursor = 0;
  while (cursor < offset) {
    const start = xml.indexOf("<", cursor);
    if (start < 0 || start >= offset) {
      break;
    }
    if (xml.startsWith("<!--", start)) {
      cursor = skipMarkup(xml, start, "-->");
      continue;
    }
    if (xml.startsWith("<![CDATA[", start)) {
      cursor = skipMarkup(xml, start, "]]>");
      continue;
    }
    if (xml.startsWith("<?", start)) {
      cursor = skipMarkup(xml, start, "?>");
      continue;
    }
    const end = findTagEnd(xml, start + 1);
    if (end === undefined) {
      return false;
    }
    const tag = xml.slice(start, end + 1);
    if (/^<\s*\//u.test(tag)) {
      stack.pop();
      cursor = end + 1;
      continue;
    }
    if (/^<\s*!/u.test(tag)) {
      cursor = end + 1;
      continue;
    }
    const qualifiedName = /^<\s*([^\s/>]+)/u.exec(tag)?.[1];
    if (qualifiedName === undefined) {
      return false;
    }
    const parent = stack[stack.length - 1];
    const namespaces = new Map(parent?.namespaces ?? []);
    for (const declaration of tag.matchAll(
      /\sxmlns(?::([^\s=]+))?\s*=\s*(["'])(.*?)\2/gu,
    )) {
      namespaces.set(declaration[1] ?? "", declaration[3] ?? "");
    }
    const separator = qualifiedName.indexOf(":");
    const prefix = separator < 0 ? "" : qualifiedName.slice(0, separator);
    const localName = separator < 0
      ? qualifiedName
      : qualifiedName.slice(separator + 1);
    const namespaceUri = namespaces.get(prefix);
    const insideRendering = parent?.insideRendering === true ||
      namespaceUri === bpmnNamespace &&
        localName === "rendering" &&
        parent?.namespaceUri === bpmnNamespace &&
        parent.localName === "userTask";
    if (!/\/\s*>$/u.test(tag)) {
      stack.push({ localName, namespaceUri, namespaces, insideRendering });
    }
    cursor = end + 1;
  }
  return stack.some(({ insideRendering }) => insideRendering);
}

export function skipMarkup(xml: string, start: number, close: string): number {
  const end = xml.indexOf(close, start);
  return end < 0 ? xml.length : end + close.length;
}

/**
 * Where each tag of `xml` begins and ends, outside its comments, CDATA sections and processing instructions. The text need
 * not be well-formed: a tag that never closes is the last one, with `null` for its end, so that no part of the text is read
 * twice and the caller knows that the rest was not read.
 */
export function* tagsOf(xml: string): Generator<Readonly<{ start: number; end: number | null }>> {
  let start = xml.indexOf("<");
  while (start >= 0) {
    let next: number;
    if (xml.startsWith("<!--", start)) next = skipMarkup(xml, start, "-->");
    else if (xml.startsWith("<![CDATA[", start)) next = skipMarkup(xml, start, "]]>");
    else if (xml.startsWith("<?", start)) next = skipMarkup(xml, start, "?>");
    else {
      const end = findTagEnd(xml, start + 1);
      if (end === undefined) {
        yield { start, end: null };
        return;
      }
      yield { start, end };
      next = end + 1;
    }
    start = xml.indexOf("<", next);
  }
}

export function findTagEnd(xml: string, start: number): number | undefined {
  let quote: "\"" | "'" | null = null;
  for (let cursor = start; cursor < xml.length; cursor += 1) {
    const character = xml[cursor];
    if (character === "\"" || character === "'") {
      quote = quote === null
        ? character
        : quote === character
          ? null
          : quote;
    } else if (character === ">" && quote === null) {
      return cursor;
    }
  }
  return undefined;
}
