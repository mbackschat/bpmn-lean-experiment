/**
 * The names of started instances (`derivedInstanceId`): spelled out up to 255 UTF-8 bytes, by their SHA-256 beyond, so no
 * name grows with the instances before it. Every case runs in both kernels (`lean-paired.ts`), the digest's from one table.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { fixture } from "./lean-paired.ts";
import type { Json } from "./population-support.ts";

const sha256 = (text: string): string => createHash("sha256").update(text).digest("hex");
const named = (commandId: string, startEvent: string, emitter: Json | null, deploymentId = 1): string =>
  fixture("instanceId", [], { commandId, deploymentId, startEvent, emitter }) as string;

/**
 * Texts and their SHA-256: the one- and two-block examples NIST publishes for FIPS 180-4, the empty text, the lengths at
 * which the padding fills a block or needs another one, and letters of two, three and four bytes.
 */
const digests: readonly (readonly [text: string, digest: string])[] = [
  ["abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"],
  ["", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"],
  ["abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"],
  ["abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu", "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"],
  ["a".repeat(54), "a3f01b6939256127582ac8ae9fb47a382a244680806a3f613a118851c1ca1d47"],
  ["a".repeat(55), "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"],
  ["a".repeat(56), "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"],
  ["a".repeat(57), "f13b2d724659eb3bf47f2dd6af1accc87b81f09f59f2b75e5c0bed6589dfe8c6"],
  ["a".repeat(62), "f506898cc7c2e092f9eb9fadae7ba50383f5b46a2a4fe5597dbb553a78981268"],
  ["a".repeat(63), "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"],
  ["a".repeat(64), "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"],
  ["a".repeat(65), "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"],
  ["a".repeat(118), "879dc4f05b19ebc3b037f4683633df1332b054cf52fa372d323c421cb893a2aa"],
  ["a".repeat(119), "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"],
  ["a".repeat(120), "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"],
  ["a".repeat(127), "c57e9278af78fa3cab38667bef4ce29d783787a2f731d4e12200270f0c32320a"],
  ["a".repeat(128), "6836cf13bac400e9105071cd6af47084dfacad4e5e302c94bfed24e013afb73e"],
  ["a".repeat(256), "02d7160d77e18c6447be80c2e355c7ed4388545271702c50253b0914c65ce5fe"],
  ["ä", "33e6d73fee82904c8d7afb78de1154d1e8dc2a0edb08120e63df5b9385c2d9cc"],
  ["€", "c4cc90ed3d26f12d4b08a75140970a7904035c31cbb4515a83f19b9003c00d1d"],
  ["😀", "f0443a342c5ef54783a111b51ba56c938e474c32324d90c3a60c9c8e3a37e2d9"],
  ["ä€😀".repeat(40), "48a08418d96bb0b692725572bb15288494215c8d39648208a66f1b966e49ef6d"],
];

for (const [text, digest] of digests) {
  test(`the digest of ${JSON.stringify(text.slice(0, 12))} of ${String(Buffer.byteLength(text))} bytes is the standard's`, () => {
    assert.equal(sha256(text), digest, "the table");
    assert.equal(fixture("nameDigest", [], { text }), digest);
  });
}

/** The command that a start of `S` spells in `bytes` bytes, its last letter `last`. */
const commandOf = (bytes: number, last = "c"): string => {
  const rest = "start:000::1:1:1:S".length + Buffer.byteLength(last);
  return "c".repeat(bytes - rest) + last;
};

test("a name of 255 bytes is spelled out and one of 256 is its text's digest with the deployment", () => {
  const spelled = `start:237:${commandOf(255)}:1:1:1:S`;
  assert.equal(Buffer.byteLength(spelled), 255);
  assert.equal(named(commandOf(255), "S", null), spelled);
  const longer = `start:238:${commandOf(256)}:1:1:1:S`;
  assert.equal(Buffer.byteLength(longer), 256);
  assert.equal(named(commandOf(256), "S", null), `start:sha256:${sha256(longer)}:1:1`);
  assert.equal(named(commandOf(256), "S", null, 4_096).slice(-7), ":4:4096");
});

test("the bound counts UTF-8 bytes, not letters", () => {
  assert.match(named(commandOf(255, "€"), "S", null), /^start:237:c+€:1:1:1:S$/u);
  assert.match(named(commandOf(256, "€"), "S", null), /^start:sha256:[0-9a-f]{64}:1:1$/u);
});

test("a throw's long name is the digest of all that started the instance, so two throws of one cascade start two", () => {
  const emitter = { processInstanceId: "I".repeat(235), elementId: "Throw", activation: 1 };
  const text = `start:1:c:1:1:1:S:249:235:${"I".repeat(235)}:5:Throw:1`;
  assert.equal(named("c", "S", emitter), `start:sha256:${sha256(text)}:1:1`);
  const names = [emitter, { ...emitter, activation: 2 }, { ...emitter, elementId: "Other" }, { ...emitter, role: "multiInstanceBody" }]
    .map((of) => named("c", "S", of));
  assert.equal(new Set(names).size, names.length);
});
