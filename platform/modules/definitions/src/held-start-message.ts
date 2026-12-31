import { HeldStartAddress } from "./contracts.js";

/**
 * What a caller reads whose ID names another start. It never simply tells them to take a new ID, since whoever only wanted to repeat a
 * start would then begin a second one.
 */
export function heldStartMessage(held: HeldStartAddress, id: "start ID" | "publication ID"): string {
  const onlyForAnother = `Use a new ${id} only if you want to start another instance.`;
  switch (held) {
    case HeldStartAddress.OtherStart:
      return `This ${id} was already used with different details. You can't add or change a business key by retrying. This request started nothing. To retry, send the original details. ${onlyForAnother}`;
    case HeldStartAddress.OtherDefinition:
      return `This ${id} belongs to a start made when this version number had another file, semantic profile or overlay. This request started nothing. ${onlyForAnother}`;
    case HeldStartAddress.Gone:
      return `This ${id} belongs to an earlier start that the engine no longer keeps. This request started nothing. ${onlyForAnother}`;
  }
}
