import { HeldStartAddress } from "./contracts.js";

/**
 * What a caller reads whose ID names another start. Only after a refused start does it simply tell them to take a new ID, since
 * whoever only wanted to repeat another one would then begin a second instance.
 */
export function heldStartMessage(held: HeldStartAddress, id: "start ID" | "publication ID"): string {
  const onlyForAnother = `Use a new ${id} only if you want to start another instance.`;
  switch (held) {
    case HeldStartAddress.OtherStart:
      return `This ${id} was already used with different details or by another person. You can't add or change a business key by retrying. This request started nothing. To retry your own start, send its original details. ${onlyForAnother}`;
    case HeldStartAddress.OtherDefinition:
      return `This ${id} belongs to a start made when this version number had another file, semantic profile or overlay. This request started nothing. ${onlyForAnother}`;
    case HeldStartAddress.OtherPerson:
      return `This ${id} was already used by another person. This request started nothing. The start made with it stays as it is. If it was yours under another name, give the operations group this ID. ${onlyForAnother}`;
    case HeldStartAddress.Gone:
      return `This ${id} belongs to an earlier start that the engine no longer keeps. This request started nothing. ${onlyForAnother}`;
    case HeldStartAddress.Refused:
      return `The engine refused the start with this ${id}, and nothing runs under it. The ${id} is used up all the same, so this request started nothing. To start an instance with these details, send them with a new ${id}.`;
  }
}
