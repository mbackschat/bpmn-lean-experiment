/**
 * Guard 9's commit-history half (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation): the shape-edit report,
 * and the failing rules that an IL record file and a `State`, `FeatureSlots` or `Hooks` field change only in a
 * `kernel-shape` commit after main's merge base; and guard 15's, that a hub changes only in one. Each rule is held against seeded commits and, as the guard itself,
 * against the branch's history; scripts/kernel-guards.test.ts holds the guards that read the tree.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { ilRecordCommits, kernelHistoryCommits, shapeFieldCommits } from "./kernel-guard-report.ts";
import { repositoryRoot } from "./kernel-guard-scan.ts";
import { hubEditScopeFindings, ilRecordScopeFindings, shapeEditReport, shapeFieldScopeFindings } from "./kernel-rebuild-model.ts";

test("guard 9 reports shape-file edits per branch, marking a kernel-shape commit accepted", () => {
  const report = shapeEditReport([
    { sha: "a".repeat(40), subject: "feat(kernel-shape): widen", files: ["Kernel/State.lean"] },
    { sha: "b".repeat(40), subject: "feat(kernel): quiet edit", files: ["packages/kernel/src/hooks.ts"] },
    { sha: "c".repeat(40), subject: "docs: nothing", files: ["README.md"] },
  ]).join("\n");
  assert.match(report, /shape edits on this branch: 2/u);
  assert.match(report, /\[accepted\]: feat\(kernel-shape\): widen/u);
  assert.match(report, /\[NOT scoped kernel-shape\]: feat\(kernel\): quiet edit/u);
});

test("guard 9 fails an IL record edit outside a kernel-shape commit", () => {
  const edit = (sha: string, subject: string, files: string[]) => ({ sha: sha.repeat(40), subject, files });
  const commits = [
    edit("a", "feat(kernel-shape): widen", ["Kernel/IL/Types.lean"]),
    edit("b", "fix(data): quiet field", ["Kernel/IL/Types/Options.lean", "Kernel/Feature/Data.lean"]),
    edit("c", "feat(kernel): untouched records", ["packages/kernel/src/il/codec.ts"]),
    edit("d", "fix(data): quiet type", ["packages/kernel/src/il/types.ts"]),
  ];
  assert.deepEqual(ilRecordScopeFindings(commits), [
    "G9 bbbbbbbb fix(data): quiet field: edits IL records outside a kernel-shape commit (Kernel/IL/Types/Options.lean)",
    "G9 dddddddd fix(data): quiet type: edits IL records outside a kernel-shape commit (packages/kernel/src/il/types.ts)",
  ]);
});

test("after main's merge base, IL records change only in kernel-shape commits", () => {
  assert.deepEqual(ilRecordScopeFindings(ilRecordCommits()), []);
});

test("guard 9 fails a State, FeatureSlots or Hooks field added or removed outside a kernel-shape commit", () => {
  const hooks = (fields: string) => `module\nnamespace Kernel\nstructure Hooks where\n${fields}\nend Kernel\n`;
  const leanHooks = hooks("  /-- Flow. -/\n  arrive : Nat → Nat := fun n => n\n  -- Notifications\n  failed : Nat := 0");
  const slots = "export interface FeatureSlots {\n  readonly parked: ParkedMap;\n  /** Held. */\n  readonly held?: (at: Ctx, by: Map<A, B>) => { readonly inner: number };\n}\n";
  const revision = (file: string, before: string | null, after: string | null) => ({ file, before, after });
  const commit = (sha: string, subject: string, revisions: ReturnType<typeof revision>[]) =>
    ({ sha: sha.repeat(40), subject, files: revisions.map((entry) => entry.file), revisions });
  const commits = [
    commit("a", "refactor(kernel): drop a hook", [revision("Kernel/Hooks.lean", leanHooks, hooks("  arrive : Nat → Nat := fun n => n"))]),
    commit("b", "feat(kernel-shape): drop a hook", [revision("Kernel/Hooks.lean", leanHooks, hooks("  arrive : Nat → Nat := fun n => n"))]),
    commit("c", "fix(kernel): retype a slot", [revision("packages/kernel/src/state/slots.ts", slots, slots.replace("ParkedMap", "OtherMap"))]),
    commit("d", "fix(kernel): add a slot", [revision("packages/kernel/src/state/slots.ts", slots, slots.replace("  readonly parked", "  readonly fresh: number;\n  readonly parked"))]),
    commit("e", "refactor(kernel): move the slots", [
      revision("Kernel/State.lean", "module\nstructure FeatureSlots where\n  parkedMap : Nat := 0\n", "module\n"),
      revision("Kernel/State/Slots.lean", null, "module\nstructure FeatureSlots where\n  parkedMap : Nat := 0\n"),
    ]),
    commit("f", "fix(kernel): rename a state field", [
      revision("Kernel/State.lean", "module\nstructure State where\n  instanceId : String\n  status : Nat := 0\n",
        "module\nstructure State where\n  instanceId : String\n  phase : Nat := 0\n"),
    ]),
  ];
  assert.deepEqual(shapeFieldScopeFindings(commits), [
    "G9 aaaaaaaa refactor(kernel): drop a hook: removes Lean Hooks.failed outside a kernel-shape commit",
    "G9 dddddddd fix(kernel): add a slot: adds TypeScript FeatureSlots.fresh outside a kernel-shape commit",
    "G9 ffffffff fix(kernel): rename a state field: adds Lean State.phase, removes Lean State.status outside a kernel-shape commit",
  ]);
});

/**
 * The earlier commits of the branch that changed a shape structure's fields outside a kernel-shape commit, exempt by SHA
 * as guard 9 allows, because the branch is not rebased: 4f294a41d removed `Hooks.failCompensation` before the guard read
 * fields (#388).
 */
const shapeFieldExemptions = new Set(["4f294a41d5c5c67c2922dce16eefd4604bd14169"]);

test("after main's merge base, State, FeatureSlots and Hooks fields change only in kernel-shape commits", () => {
  const commits = shapeFieldCommits();
  assert.deepEqual(shapeFieldScopeFindings(commits.filter((commit) => !shapeFieldExemptions.has(commit.sha))), []);
  // The reader must see every structure in the tree's own files, so a moved or renamed declaration cannot read as clean.
  const files = ["Kernel/State.lean", "Kernel/State/Slots.lean", "Kernel/Hooks.lean", "packages/kernel/src/state.ts",
    "packages/kernel/src/state/slots.ts", "packages/kernel/src/hooks.ts"];
  const deleted = shapeFieldScopeFindings([{ sha: "0".repeat(40), subject: "chore: delete", files,
    revisions: files.map((file) => ({ file, before: readFileSync(path.join(repositoryRoot, file), "utf8"), after: null })) }]).join("\n");
  for (const language of ["Lean", "TypeScript"]) {
    for (const structure of ["State", "FeatureSlots", "Hooks"]) assert.match(deleted, new RegExp(`removes ${language} ${structure}\\.`, "u"));
  }
});

test("guard 9 reports an edit to a hub's laws module as a shape edit", () => {
  const report = shapeEditReport([{ sha: "d".repeat(40), subject: "feat(kernel): law", files: ["Kernel/Laws/State.lean"] }]).join("\n");
  assert.match(report, /shape edits on this branch: 1/u);
  assert.equal(shapeEditReport([{ sha: "e".repeat(40), subject: "feat(kernel): law", files: ["Kernel/Laws/State/Tree.lean"] }])[0], "shape edits on this branch: 0");
});

test("guard 15 fails an edit to a hub or a hub's sub-module outside a kernel-shape commit, a comment's included", () => {
  const edit = (sha: string, subject: string, files: string[]) => ({ sha: sha.repeat(40), subject, files });
  assert.deepEqual(hubEditScopeFindings([
    edit("a", "docs(kernel-shape): a State docstring", ["Kernel/State.lean"]),
    edit("b", "docs(kernel): a State docstring", ["Kernel/State.lean"]),
    edit("c", "fix(flow): a law about a tree", ["Kernel/Laws/State/Tree.lean", "Kernel/Feature/Flow.lean"]),
    edit("d", "refactor(kernel): a hooks module", ["packages/kernel/src/hooks/rules.ts"]),
    edit("e", "fix(flow): no hub", ["Kernel/Feature/Flow.lean", "Kernel/Laws/Flow.lean", "packages/kernel/src/statements.ts", "Kernel/StateOfTheArt.lean"]),
    edit("f", "feat(data): an IL type", ["packages/kernel/src/il/types/options.ts"]),
    edit("g", "fix(laws): Hooks laws", ["Kernel/Laws/Hooks.lean"]),
  ]), [
    "G15 bbbbbbbb docs(kernel): a State docstring: edits a hub outside a kernel-shape commit (Kernel/State.lean)",
    "G15 cccccccc fix(flow): a law about a tree: edits a hub outside a kernel-shape commit (Kernel/Laws/State/Tree.lean)",
    "G15 dddddddd refactor(kernel): a hooks module: edits a hub outside a kernel-shape commit (packages/kernel/src/hooks/rules.ts)",
    "G15 ffffffff feat(data): an IL type: edits a hub outside a kernel-shape commit (packages/kernel/src/il/types/options.ts)",
    "G15 gggggggg fix(laws): Hooks laws: edits a hub outside a kernel-shape commit (Kernel/Laws/Hooks.lean)",
  ]);
});

/** The commits after main's merge base that edited a hub outside a kernel-shape commit before the rule existed, exempt by
 * SHA: the branch is not rebased. */
const hubEditsBeforeTheRule = new Set([
  "66f04b57644b328d54338dd406023abd3f8d6a66", "daadf02b9aa7d4a315faf732d77ae529e926aa00",
  "b78a89de6e61b4cf009b94e34bae3ee8f9c8c846", "e02e0c0143071244411ae95709dd100a685cdd82",
  "6c22375cd1b9d6dbc4bd9377eda607a7314d9376", "e27a616cb59416035e41ddf7897ac37f30b64f47",
  "59998bad1a80ceb3a6baef482dbb32f457f37db4", "adf78e6bc798f94c050463062faecbe4e4bc9490",
  "40819d6686dd613ddd93fcc820dc531b71df4553", "1c292c69b21264aff1598755c68af228c6efbd6a",
  "7485ac0c0f76adac2ecc3fb0f74adc65d1989161", "5a0eb3eb24e63975768f7efba21bd05a9ef8a485",
  "9bbdfff7d68ce3eccb3190691a196c332063da7b", "24091d28cadc84096794f87014766a1064d94b3c",
  "5a14cb2207e5beec64ac8c62d5308604441e1612", "fdc155cdc7af7b2262fbc27b0575ffe8576a89e7",
  "6ca3ea272e2f2ea90d1d9e62b4b4a51202da63d4", "2e26cc19c85927ad31a3b38758dafc0fe855871f",
  "2d7073b8882da47c4f0f66feb068de5c6401963e", "dc67c0a74a674c6b57e346e478e42f908bbf93c4",
  "b24b9ee213795984c736fa5e6b499ac7ffb2845a", "3350271466a453a25bfc7436af1594812105f900",
  "d535c8cbd44ef131a9d827a64a03aa90f5bf393b", "3e25c73f5442c6b3469ddd3b4b2d64b50b298e30",
  "c39bd3d7790e31360acbf56bbeb0074d3c23f325", "0352872ce9cb72f3f8b6278d5d18a0099c342ae9",
  "a3540f45467a0425113ba3f02ab97978df795fa1", "fa61c3da7552fd404f2d694a6eb05cf497535517",
  "719e1608ddc57e40b82c59a3a47df2e8c178c621", "edb4d3f7afbb108b087ab733b847e1d543665982",
  "31167b5fb513947ae1bce5feaf7f1c02dff58e21", "4eb59ffe85610fa53325b566d5a2d1a7afe5f26b",
  "9cb9635349f2d0d48555569f172cd3b13443a5a1", "4f294a41d5c5c67c2922dce16eefd4604bd14169",
  "388c621d4938d9ed516cfdae3dcf0770f9e314bb", "dcaa89caec0bf997dedb0db87ed4016beca94ae5",
  "f245f269ed3831488611c3acec3fb18e918a2a43", "97df7d9f82ac9804700c6b2a93dc2b2f571f06af",
  "bcb9cee0361314b1427e9ad0e6772add7a0c519f", "28b1c5f0f04fa01ae5213f599e8c42f36a573134",
  "b348772f6e83c84d60541650537781b49e6a0320", "af9640552c8522a3b87cbe730a4d91db6f34ee40",
  "fb8107f20b614a311d1a0d2bfe75acde78b2b30c", "366b6ac582555e5caa31ebdb29f0567b3754615e",
  "4f1a4eae9ff7b1c328ca1da96c5f80df4d6f3513", "ee75e8fa09010682a6107b1e7c61331149d85fa4",
  "9accf5c42163563c3df305dd89b17577df1e4b3f", "949c9a646555cd19b827627e302bc05348ce0d2b",
  "4e6020651364c44b31c563081f68ff9d1f3da5ce", "611d139a9f4bfeae0d377e6d8269ede477fee99a",
  "d47c4b707d67b70d580d9cef07543258a2552e8f", "9dc882e2d2f61da22d75828ca251cd7a6a564ce3",
  "a240cf9325f840832d37ccdafc0c726326cf5cd7", "e4afde550a337a0399e7c2e77adf6216bb13b41c",
  "5b83844488e4d835aa5d1b0ed479ee1d2891bc65", "159087d47946a963804c184766f59f8c98b9ec15",
  "1dc60c17db21825cd775d750a739c6bb463ecc0b", "7aab5c949a0f153a7c066232126212541e05f608",
  "bfb026949edf3a82170191a3e2dde2c7238124b5", "33e9e45a4a39c907bc318a2cb99aba2c0f6de26c",
  "748e28a8fb73042430f84cef95e0afe392f7a520", "70c5eb6eadecd57fcc079fba45450cacd5e41913",
  "3eef4b9dc22b9d7ac3914bb5f58475fb6bd4a28e", "631e8f03326970629f3ecaead242883808ae227c",
  "044aaad21e67aed885bc922288ebd1e185f58e3f", "0ce3ecd5fc7019d675a595056acb9981084ce9d7",
  "c635b3ab6f64ab41b0256f6a28c0e691f30040d1", "3acd0d7e3b10bbebc37a3560afabe598e1bbf93a",
  "661d1c27e9af52adf07ce0ba86c226714ab62351", "feca855ca319f1ac9d7d2711e0baa391711d7b2a",
  "5cd0ec87632747d98b150b998cbd77f9681e9449", "1805d4e6a976d96d02b084e21b0a4d09e368e8f0",
  "eaa5c3cba8e57199d40d6a39ade4860530c9b85f", "bb4bde4e084da746dedc693b28d29d8cc6957502",
  "19eadb68bbeebe0c4a268f29104e929e0f2eb66f", "5f1788134e27864e7d61405dbc72cd730831adca",
  "db562fe7c09485b6b2a82342238ec2db0633fa8d", "3b70a70d0bc8f85112ce7687107ecbf6e7dab309",
  "d06c553e67a9a3f608e657728fcebfaf3b94da0b", "1bc8e5bcc9c903ffac4331873d465249ffe336e0",
  "adca5c5ebc6b5865b9493367a639564184ac3579", "0dc74a653e9e685b121e8808d856e9ce8f07153d",
  "63bda9dfedcecf90f88c05af7cf2dcea4f323f16", "5f887f15ea871bcf0aa8b5269dd9721b4c61ee99",
  "fa04dfa2672b538d9f605e09468307d49f4c2e22", "ddf312b555efb39f55f47bdf6724d8af8db2a357",
  "dbefed16a9617ea844498c6c918500ae6bcca619", "9109b711385db0cfb1656b272e682ccacb87e82f",
  "ede0b4fd8df20967592777f6372c94a4f5163ea5", "723a5a03c16c5516586ef67606df3a5bcbe9319d",
  "b4212e5cffa46835968b391e6a9ea3dd8810fc2e", "0fb024a8d1c7f032c2ff2b1bb485bfbd6055c5cb",
  "844cc32fd6918d4fa12098083628e883e3e13e68", "47a5d2e03ae7b6c8c1ccdf0168619d9434001416",
  "86cbd5ad7d169b600099ca2e54971f681d673769", "9cbc1c9af084574f8643a651ed69dcc0c20caae6",
  "d23c2601985e857fc45b2c4c8a20210a58691f4c", "fde77f49a1729001b55f76e40d3e6de109be877f",
  "8891b80a141cde528ce2c11eb8a5d03810a68602", "6bb4aa73bc33f4bf346c892b2474836f2a3b3ee8",
  "cbf6866fcccc3f9b9ad267287df94c8855eedfc2", "2158a31f5be655236e37f7bb0032e29d47866f04",
  "388552027f0a1bec87b656413ce7260c0b9a7368", "89c0e0da309f5adef4c4396f3aa72e8d3f7e149d",
  "225ce3028244234a141a50baa1d057b84a413177", "df1f479ee3c09583dde24f457f70fd4bfad9bd31",
  "e7d98ed193b821b87aede66723344a3b6f2bcc79", "580a4a6c0f638373ce7789a19e5ff7582756a11e",
  "97bd4560dd205e2cca945b59046345de6fcea8c8", "db75391884d02c473678a033ce800c3b86216068",
  "a6295aedbd404b5bdc5c8c1597bc4972dbb7bf6b", "2fe25f19f84ef25f1feab6fb77a8953b40c81bca",
  "f73cf91e5c0b20f05a1357b4aa878d82fdc8e34c",
]);

test("after main's merge base, a hub changes only in kernel-shape commits", () => {
  assert.deepEqual(hubEditScopeFindings(kernelHistoryCommits().filter((commit) => !hubEditsBeforeTheRule.has(commit.sha))), []);
});
