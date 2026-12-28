import metamodelManifest from "./bpmn-2.0.2-semantic-process-metamodel.json" with {
  type: "json",
};
import { asElement, asElementArray, localNameOf } from "./moddle-graph.js";
import type { ElementRecord } from "./moddle-graph.js";
import { tagsOf } from "./opaque-rendering-retention.js";

type ContainmentCardinalityMismatch = Readonly<{
  property: string;
  sourceOccurrences: number;
  projectedOccurrences: number;
  expectedOccurrences: number | null;
}>;

export type ExactContainmentCardinality = Readonly<{
  property: string;
  projectedType: string;
  xmlLocalName: string;
  expectedOccurrences: number;
}>;

type SingletonContainmentSpec = Readonly<{
  ownerType: string | null;
  property: string;
  xmlLocalNames: ReadonlyArray<string>;
}>;

/**
 * Preserves exact containment cardinalities before raw BPMN source is discarded.
 *
 * The parser exposes neither the discarded value nor a warning, so comparing its projected owner
 * properties with the exact XML element occurrences is the only way to preserve the manifest's
 * upper bound before the raw source is discarded. Selected source checkpoints can additionally
 * require an exact occurrence count for repeatable containments. This is a cardinality check, not
 * a second BPMN parser: `bpmn-moddle` still owns namespaces, structure, values, and references.
 */
export function firstContainmentCardinalityMismatch(
  xml: string,
  elements: ReadonlyMap<ElementRecord, unknown>,
  exactCardinalities: ReadonlyArray<ExactContainmentCardinality> = [],
): ContainmentCardinalityMismatch | undefined {
  const opened = startTagCounts(xml);
  const generic = genericDescendants(elements);
  for (const property of metamodelManifest.properties) {
    if (!property.containment || property.upper !== 1) {
      continue;
    }
    const spec = singletonContainmentSpec(property.owner, property.name);
    if (spec === undefined) {
      return {
        property: `${property.owner}.${property.name}`,
        sourceOccurrences: -1,
        projectedOccurrences: -1,
        expectedOccurrences: null,
      };
    }
    const sourceOccurrences = spec.xmlLocalNames.reduce(
      (count, localName) => count + (opened.get(localName) ?? 0), 0,
    );
    const projectedOccurrences = [...elements.keys()].filter(
      (element) =>
        (spec.ownerType === null || element.$type === spec.ownerType) &&
        asElement(element[spec.property]) !== undefined,
    ).length + generic.filter((element) => spec.xmlLocalNames.includes(localNameOf(String(element.$type)))).length;
    if (sourceOccurrences !== projectedOccurrences) {
      return {
        property: `${property.owner}.${property.name}`,
        sourceOccurrences,
        projectedOccurrences,
        expectedOccurrences: null,
      };
    }
  }
  for (const cardinality of exactCardinalities) {
    const sourceOccurrences = opened.get(cardinality.xmlLocalName) ?? 0;
    const projectedOccurrences = [...elements.keys()].filter(
      ({ $type }) => $type === cardinality.projectedType,
    ).length;
    if (
      sourceOccurrences !== cardinality.expectedOccurrences ||
      projectedOccurrences !== cardinality.expectedOccurrences
    ) {
      return {
        property: cardinality.property,
        sourceOccurrences,
        projectedOccurrences,
        expectedOccurrences: cardinality.expectedOccurrences,
      };
    }
  }
  return undefined;
}

function singletonContainmentSpec(
  owner: string,
  property: string,
): SingletonContainmentSpec | undefined {
  switch (`${owner}.${property}`) {
    case "BaseElement.extensionElements":
      return {
        ownerType: null,
        property,
        xmlLocalNames: [property],
      };
    case "SequenceFlow.conditionExpression":
      return {
        ownerType: metamodelManifest.compilerProjection.sequenceFlowType,
        property,
        xmlLocalNames: [property],
      };
    case "TimerEventDefinition.timeDuration":
      return {
        ownerType: metamodelManifest.compilerProjection.timerEventDefinitionType,
        property,
        xmlLocalNames: [property],
      };
    case "Activity.loopCharacteristics":
      return { ownerType: null, property,
        xmlLocalNames: ["loopCharacteristics", "standardLoopCharacteristics", "multiInstanceLoopCharacteristics"] };
    case "MultiInstanceLoopCharacteristics.completionCondition":
      return { ownerType: null, property, xmlLocalNames: [property] };
    default:
      return undefined;
  }
}

/**
 * The elements the parser keeps generic inside an extension element, every child of each kept with it: a BPMN element
 * there, such as a timeout task listener's `timerEventDefinition` (`BpmnParse.java:3101`), is retained whole, never
 * dropped, so each of its occurrences counts as projected.
 */
function genericDescendants(elements: ReadonlyMap<ElementRecord, unknown>): ReadonlyArray<ElementRecord> {
  const found = new Set<ElementRecord>();
  const walk = (element: ElementRecord): void => {
    for (const child of asElementArray(element.$children) ?? []) {
      if (found.has(child)) continue;
      found.add(child);
      walk(child);
    }
  };
  for (const element of elements.keys()) {
    for (const value of asElementArray(asElement(element.extensionElements)?.values) ?? []) walk(value);
  }
  return [...found];
}

/** How many elements of each local name `xml` opens. What a comment or a CDATA section holds is text, whatever it looks like. */
function startTagCounts(xml: string): ReadonlyMap<string, number> {
  const counts = new Map<string, number>();
  for (const { start, end } of tagsOf(xml)) {
    const name = /^<(?:[^\s<>/:]+:)?([^\s<>/:]+)(?=[\s/>])/u.exec(xml.slice(start, end + 1))?.[1];
    if (name !== undefined) counts.set(name, (counts.get(name) ?? 0) + 1);
  }
  return counts;
}
