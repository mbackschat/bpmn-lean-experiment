import { createElement } from "react";

/** Below an answer without a match, why one might be missing. Nothing where there is no reason to tell. */
export function WhyMissing({ reasons }: Readonly<{ reasons: readonly string[] }>) {
  return reasons.length === 0 ? null : createElement("div", null,
    createElement("h3", null, "Why a match might be missing"),
    createElement("ul", null, reasons.map((reason) => createElement("li", { key: reason }, reason))));
}
