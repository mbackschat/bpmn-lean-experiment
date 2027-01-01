import type { ReactNode } from "react";

import type { OperatorRight } from "./signed-in-person.ts";

/**
 * Shows `children`, which let the person do something that the server takes from the operations group alone, only where that person is in it,
 * and else who can do it. `what` completes "Only members of the operations group can …", and `otherwise` says what everybody still has.
 */
export function OperatorOnly({ operator: { isOperator }, what, otherwise, children }: Readonly<{ operator: OperatorRight; what: string; otherwise: string; children: ReactNode }>) {
  switch (isOperator) {
    case true: return children;
    case null: return <p>Checking whether you can {what}…</p>;
    case false: return <p>Only members of the operations group can {what}. Ask one of them, or ask whoever runs the platform to add you to the group. {otherwise}</p>;
  }
}
