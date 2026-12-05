/**
 * The edits of the cost-witness mutants (`cost-witness-table.ts`) that the loader applies to a witness's build: every
 * edit of every mutant of the witness, each once, in the built module it names with the scan module imported as `__cw`.
 */
import { type Edit, mutants, type WitnessId } from "./cost-witness-table.ts";

/** The edits of the mutants of `witness`, one per distinct stretch, none for an unknown witness. */
export function witnessEdits(witness: string): readonly Edit[] {
  const edits = Object.values(mutants).filter((mutant) => mutant.witness === witness as WitnessId).flatMap((mutant) => mutant.edits);
  return edits.filter((edit, at) => edits.findIndex((other) => other.from === edit.from && other.module.source === edit.module.source) === at);
}

/** `text` with the edits that name its module applied, each once, and the scan module imported as `__cw`; a stretch that is not there once fails. */
export function editedText(url: string, edits: readonly Edit[], text: string): string {
  const mine = edits.filter((edit) => edit.module.test(url));
  if (mine.length === 0) return text;
  const edited = mine.reduce((current, edit) => {
    const found = current.split(edit.from).length - 1;
    if (found !== 1) throw new Error(`a cost-witness edit of ${url} matches ${String(found)} places, not one: ${edit.from.slice(0, 80)}`);
    return current.replace(edit.from, () => edit.to);
  }, text);
  return `import * as __cw from ${JSON.stringify(new URL("./cost-witness-scan.ts", import.meta.url).href)};\n${edited}`;
}
