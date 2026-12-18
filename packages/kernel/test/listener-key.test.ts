/**
 * The opaque key of a listener request (`ListenerHolder.listenerKey` in `Kernel/State/Issue.lean`, `listenerKey` in
 * `packages/kernel/src/state/issue.ts`):
 * the `listenerKeys` fixture encodes fixed holders that cover every form a key writes, each unit root and step, fresh and
 * committed issues, every role, a called instance, every holder and every event, and texts whose UTF-8 and UTF-16 lengths
 * differ or that hold the encoding's delimiters. The unit pairing holds Lean's answer to the TypeScript one, so the two
 * encoders agree on every key below.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { fixture } from "./lean-paired.ts";

const keys = (): string[] => fixture("listenerKeys", [], {}) as string[];

test("every listener holder, event and position encodes as its fixed key text", () => {
  assert.deepEqual(keys(), [
  "on1:I1:Tc3;0;e0;",
  "on1:I1:Tc3;0;c0;",
  "on1:I1:Tc3;0;t0;",
  "on1:I1:Tc3;0;s12;",
  "on1:I1:Tc3;0;s0;",
  "on1:I1:Tc3;1;s0;",
  "on1:I1:Tc3;2;s0;",
  "on1:I3:T;1c3;0;s0;",
  "on1:I1:Tc13;0;s0;",
  "on4:I1:T0:c3;0;s0;",
  "on2:é4:𝔘c3;0;s0;",
  "okn1:I4:CallfI2;t2;s0;1;1:TfI2;t2;s0;2;0;s0;",
  "pn1:Is0;",
  "pkn1:I4:CallfI2;t2;s0;1;s0;",
  "fn1:I1:Tc3;0;1:Fs0;",
  "fn1:I1:Tc3;0;3:F;1s0;",
  "on1:I1:TfS0;0;0;s0;",
  "on1:I1:TfI0;0;0;s0;",
  "on1:I1:TfD1;3:Sub1;0;0;0;s0;",
  "on1:I1:TfO1;3:Sub1;1:T3;2;0;0;0;s0;",
  "on1:I1:TfF1;3:Sub1;2:MI4;0;0;0;s0;",
  "on1:I1:TfR1;3:Sub1;-5;0;0;0;s0;",
  "on1:I1:TfR0;+1;3:Sub1;1:T3;6;0;0;0;s0;",
  "on1:I1:TfI1;s1;0;0;s0;",
  "on1:I1:TfI1;t2;0;0;s0;",
  "on1:I1:TfI1;i3;0;0;s0;",
  "on1:I1:TfI1;o4;5;0;0;s0;",
  "on1:I1:TfI1;f6;7;0;0;s0;",
  "on1:I1:TfI1;r8;9;0;0;s0;",
  "on1:I1:TfI2;t2;s0;0;0;s0;",
  ]);
});

test("no two of the fixture's holders, events or positions share a key", () => {
  const all = keys();
  assert.equal(new Set(all).size, all.length);
});
