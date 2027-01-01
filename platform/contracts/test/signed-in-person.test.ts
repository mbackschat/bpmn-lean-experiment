import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicMe } from "@bpmn-lean/platform-contracts";

const anna = { person: "Änna", groups: ["reviewers"], isOperator: false, signIn: { kind: "gateway", signOutUrl: "/oauth2/sign_out" } };

test("decodes as whom the server takes whoever asks, with and without a way out", () => {
  for (const me of [anna, { ...anna, groups: [], signIn: { kind: "gateway" } }, { person: "demo-user", groups: [], isOperator: true, signIn: { kind: "singleUser" } }]) {
    assert.deepEqual(decodePublicMe(structuredClone(me)), me);
  }
});

test("refuses what does not say it in full", () => {
  const { signIn, ...withoutSignIn } = anna;
  for (const [broken, why] of [
    [withoutSignIn, /^me/u], [{ ...anna, person: "" }, /me\.person/u], [{ ...anna, groups: ["a", 1] }, /me\.groups\[1\]/u], [{ ...anna, isOperator: "yes" }, /me\.isOperator/u],
    [{ ...anna, more: 1 }, /^me/u], [{ ...anna, signIn: { kind: "password" } }, /me\.signIn\.kind/u], [{ ...anna, signIn: { kind: "singleUser", signOutUrl: "/out" } }, /me\.signIn/u],
    [{ ...anna, signIn: { ...signIn, signOutUrl: "" } }, /signOutUrl/u],
  ] as const) assert.throws(() => decodePublicMe(broken), { message: why }, JSON.stringify(broken));
});
