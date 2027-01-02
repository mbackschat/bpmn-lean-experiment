/**
 * Guard 8's same-commit half (`pairedChangeFindings` in scripts/kernel-structure.ts): seeded commits, and the branch's
 * history after main's merge base.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelHistoryCommits } from "./kernel-guard-report.ts";
import { pairedChangeFindings } from "./kernel-structure.ts";

const commit = (sha: string, message: string, files: string[]) => ({ sha: sha.repeat(40), subject: message.split("\n")[0] ?? "", message, files });

test("guard 8 fails a commit that changes one half of a paired module without a mark naming that module", () => {
  assert.deepEqual(pairedChangeFindings([
    commit("a", "fix(flow): both halves", ["Kernel/Feature/Flow.lean", "packages/kernel/src/feature/flow.ts", "Kernel/Laws/Flow.lean"]),
    commit("b", "fix(flow): Lean alone", ["Kernel/Feature/Flow.lean", "Kernel/Laws/Flow.lean"]),
    commit("c", "fix(mi): TypeScript alone", ["packages/kernel/src/feature/multi-instance.ts"]),
    commit("d", "docs(flow): a Lean docstring\n\nguard-exception(8): feature/flow: a docstring with no TypeScript counterpart", ["Kernel/Feature/Flow.lean"]),
    commit("e", "fix(mi): another module named\n\nguard-exception(8): feature/flow: names a module this commit leaves alone", ["Kernel/Feature/MultiInstance.lean"]),
    commit("f", "fix(codec): the State codec and the index", ["packages/kernel/src/state/codec.ts", "packages/kernel/src/index.ts", "Kernel/Proofs/Step.lean"]),
    commit("g", "fix(mi): a bare mark\n\nguard-exception(8): feature/multi-instance: short", ["Kernel/Feature/MultiInstance.lean"]),
    commit("h", "fix(mi): marked\n\nguard-exception(8): feature/multi-instance: a termination proof, which TypeScript has no counterpart of", ["Kernel/Feature/MultiInstance.lean"]),
  ]), [
    "G8 bbbbbbbb fix(flow): Lean alone: feature/flow changes in Lean alone, with no guard-exception(8) line naming it",
    "G8 cccccccc fix(mi): TypeScript alone: feature/multiinstance changes in TypeScript alone, with no guard-exception(8) line naming it",
    "G8 eeeeeeee fix(mi): another module named: feature/multiinstance changes in Lean alone, with no guard-exception(8) line naming it",
    "G8 gggggggg fix(mi): a bare mark: feature/multiinstance changes in Lean alone, with no guard-exception(8) line naming it",
  ]);
});

/**
 * The commits after main's merge base that changed one half of a paired module before the rule existed, exempt by SHA:
 * the branch is not rebased.
 */
const unpairedBeforeTheRule = new Set([
  "4c2c8ac188fbe8fe657e838b1faf72fc09c326b9", "ec1a4608c9faf5fcff30a79842cbf2f33a97d13c",
  "20ec66c22610a173406f3bc62d0cb19f2bf00ac3", "1c53823208ae363cee6abd6aaf52e1a91d7ad515",
  "daadf02b9aa7d4a315faf732d77ae529e926aa00", "02b624582b8c68661f07047adee2f9b63ec38884",
  "ab55d2c9ba875dbfad330e45fe47c565e5a409ae", "c9bfbbc713d87a79a15e0df5ef32b3445a22a6a9",
  "f4e7da93a60b3fac35a498e30d966ffacefedae8", "4c4787308bc64f197b642cd5690d5e37efd55c62",
  "59998bad1a80ceb3a6baef482dbb32f457f37db4", "149791bd6786b23bd8e6de97b801506f151df916",
  "b8b660c3f90e08f147ed5ec6fac766a7ad099007", "d71ca032e5a3648f8bc38bc8cfb7d80f9f5c3ef7",
  "0788f13d94be22daf93134aa807b672d3e516083", "7485ac0c0f76adac2ecc3fb0f74adc65d1989161",
  "d350e3aafbe73401e4b0b9ae45af51269cb4fa6f", "5a14cb2207e5beec64ac8c62d5308604441e1612",
  "2bb1d91c4603e7607c7032261250c3d56796304d", "bd472e86aa508278940d1885f6b2a6b46ddbbb70",
  "6ca3ea272e2f2ea90d1d9e62b4b4a51202da63d4", "1ac85db64fdfcb670b68e98e8a5de921cd1ed71f",
  "b4d227dbd01da133635d813590d2154b6211d885", "f6fc0cf3b3995bb5c9f944ff0d7156d488cc2574",
  "f5a3766576178a7f8622866261ac53a3b69ec1d7", "a0e413ee40b744483f1934e74b85ea41f262d0e5",
  "3350271466a453a25bfc7436af1594812105f900", "99835304484a4b0b2796d7189de5cd3c4266ca15",
  "4bccd6951d264e7131e724d47cf90c8ad39e25ab", "9e869ffd8fb4316b16b27046c9d4a5f610be965e",
  "a4de71f5f5cd33a30b7b1ea1f5d493f1097a3072", "3fe2149e2683c0e9ff8c1210961bb7076c85a176",
  "b958846f8a19692cdfad5220779cc0b5ac8be9c0", "c951303156bf70cb4f270cb81cb1bbc1d45a7de0",
  "06e66d7ac204e373e423dc8dec4282e757c6600a", "c08489ad089b8ac86b03daabc19b52c984b7de5a",
  "97583f487fc164f02e2c9fcd195bc1814e65f485", "77ca1aca8b79726fac0e5f2d0eed17d5317fd2dc",
  "c39bd3d7790e31360acbf56bbeb0074d3c23f325", "65f92b5648ac391084802f0cc21a7ab01146828d",
  "1193a5398d82dd05f434f6db2092a460d365fb29", "7d4226ab8ff2f8693f1225b3532f2d5a3020683e",
  "dfe6822f565c250af24d58e5e900f30cd2c32866", "7c3917d7eb21bd5661fa4f871d05c38955812233",
  "0091f1d8fad2b140079046b676f7935b9e924991", "f91440a9db758b6b0de0ea91f9e9c8c5cc7aeabd",
  "dc80496652faf79167de767f1a1bc316979adb74", "78225f2b21e2e88738fb5b32001830612c84a0bc",
  "c893efd2312fe8f7412899e1e2b54a6d03abe13d", "bdf5a7dd068b5c156254adbe229417b7b7ec8137",
  "11e7409f056666428795dc0654a00b371f24080e", "a26936910ad5aa44e2455682e47d7fa8e81ca215",
  "3c70c853d60eb36880bdae713c29536f88078dff", "747ff18c8aeba8815de0f3e99d25444682a7053a",
  "876e891a8ddcbd5d4b367feb31a3db154a260379", "359390e5e4914290eb0fc26154fbd91b87b8bb8c",
  "719e1608ddc57e40b82c59a3a47df2e8c178c621", "1e0f6882383c3977a0b6ce07c6805943dd6e7936",
  "a0174485527bc1f066d16f86c0dade1996b17655", "14df1d488b275e36254508482610efb1663c7db0",
  "bb8e9958b9228cd3de8c03ce6593543812c04cd1", "f723d8a83415b21fe9611821e0973ff66f44f0c6",
  "c4c42cf0d4447141d67500fd71aee4251d96a00a", "d18447c5c1503567c1c00e7ee3325973b96936b9",
  "7e24b1fb54258d1ba85f738da200909fdbf504a3", "b727fc678b178eb252c21be5d88a7a6a0da1f7f6",
  "31167b5fb513947ae1bce5feaf7f1c02dff58e21", "775ff17afa9b9d5bfa2737930b5d79fbe52fb6c6",
  "80cfc73454b6050d7de936c90ab46edf336a32af", "9cb9635349f2d0d48555569f172cd3b13443a5a1",
  "c41cee75e35cda3c8e0a476686758e03bb3f79be", "d3d320a9c89707025a54e6b037427c5e86c5e7b6",
  "7476a28c92e23445547cab46ddafa66253f7f3bf", "86f04b5588aa7e0f65926d1cbef38342f301b6e9",
  "dcaa89caec0bf997dedb0db87ed4016beca94ae5", "f245f269ed3831488611c3acec3fb18e918a2a43",
  "d9663ee375719eadf64195796c9e0319695dd206", "2f4909fd4d70ffedf08f43c24e5524a2ad3ced7f",
  "c54d5c1a46a00b86b4b4513289d3f5dda327a64c", "567b5f84d72af4390760efbe9c2a6c673102b7d3",
  "259fd848b59bdb2aa2c4840d1362f03b0c8bfb31", "58b670f7d1436bb9657f1e1d3d6ca0c22df026c0",
  "eb04a8bf0c7f175882e152642896b6c5c9122c6a", "9fdc74acfc4086264174faf2d2653ee3f7cca147",
  "775d7c5e2498de7e5ae0296f39b6e4f5e197612e", "aa9b44e1d6bec00227e6cbb8f2d71901b043eee8",
  "821735fa60524b5ce6b8f54b70eb63f6d2d4b5dd", "cf36a90d8b5f7c8db62c2f0d0111d20ce26754af",
  "4f1a4eae9ff7b1c328ca1da96c5f80df4d6f3513", "ee75e8fa09010682a6107b1e7c61331149d85fa4",
  "a240cf9325f840832d37ccdafc0c726326cf5cd7", "0801cfaec4856a567f4a63e8abc1aa50bae9c382",
  "813f7769440ff348c4d9f6dc3bfa18a8fd4ce5ad", "52bb0d5f0dbab7739eb11509f2168b3dd2844dea",
  "33e9e45a4a39c907bc318a2cb99aba2c0f6de26c", "cefee08127bb9b653f8b0debbcaff4b127831891",
  "55446f6d83bf239787d965f5a5c230411c0cbc10", "09b09d02037e03f78fe5669a3115e4e39147e8d0",
  "0fbc6e9eb9dda70706ba9c840cad8dd05ad1cee0", "23523957fe9f974eb6b23e81d95f1030dda11c30",
  "ef1d94de020106015533207f09f5257ebc6d9bcf", "ab238fe9a500fc0b42c4cdb97211211361f4441e",
  "631e8f03326970629f3ecaead242883808ae227c", "5c352d4fc4e87e85d1d472ea7d23b073986647b5",
  "0ce3ecd5fc7019d675a595056acb9981084ce9d7", "10a5de64e7b3205e096629f1ad77d24f563f019f",
  "59a28f85508fdb223fce6faeaa3f28e1cf303f37", "19eadb68bbeebe0c4a268f29104e929e0f2eb66f",
  "26bee688552370e3056e1e11f87c1f675c5ba65e", "63e8b5eb68156ea0005a3c4798dafa886a252365",
  "3b70a70d0bc8f85112ce7687107ecbf6e7dab309", "6036d089ee054ec265675fb65011230862b33476",
  "fc8e51be3939096ee0b75027b8cfc11e3b300163", "9b665eb6f5fd4582868a8cb1e9fd4ce5d70807b3",
  "232b77a6200b3c629cd9f0f5304cd228036f29d2", "4ea425ac6a546104c1a8b1e43f2f82d6a0b40faf",
  "d06c553e67a9a3f608e657728fcebfaf3b94da0b", "1ef6e5dcc0c8f4670cea34f393a46a2ea12dc872",
  "8432140d5ff992f9da71cbe6f003d63e096a088b", "f860e698b227d1a3e4491cdd180a53cc7392d9d5",
  "f24719f2fdd909b5bcb6f475f53f9d6f7bced76d", "cf65478989e33e6c50293f7cf8b2e73ab4273ae0",
  "f54a57d3a21841113fdc6e23d146fd13e590b7b6", "d00d52fd6b6b494befa35a885977589db2b31ec7",
  "ce58011dcc1e67b52b3e21202f0aeb8a568d072b", "5e28cc46e42e67483eb5fa2049631ac58599c19a",
  "73825f3542041c9b1fcc375132af09a6c5c5189d", "1c2573802cd1efa7e406d47a060583aa533f4c92",
  "0d1845471af80bb15ea77ae6a14bff0beac40c22", "21c3d642ece737e214fae60eb245eada8ea74dc9",
  "bfc2be08d95a84d59860cf85cec9f0068f553793", "5f887f15ea871bcf0aa8b5269dd9721b4c61ee99",
  "fa04dfa2672b538d9f605e09468307d49f4c2e22", "ddf312b555efb39f55f47bdf6724d8af8db2a357",
  "ede0b4fd8df20967592777f6372c94a4f5163ea5", "b4212e5cffa46835968b391e6a9ea3dd8810fc2e",
  "78b485d41ecde69406864fc529d399151160c2ee", "fd7a3acdece2534a42ad6db7b9c15b6cfe730dcc",
  "d23c2601985e857fc45b2c4c8a20210a58691f4c", "fb96f2412d6546cdd20375ba4675b305131c036e",
  "5950055a0d2691b3815acfbb8e8810e8a6f4e7f5", "546bd89a8ac89b7a9fd856e21ff59d32afe99678",
  "aa8c87486fddec6efb53aca52a53f948c1e69d4f", "d4b6da42ea5db74dc32f131c04ac8ef192ffa38f",
  "aa7adc3905bab92f93e4f8fcb5b3457688aa3cef", "2155bbc0982d6833cac2ea7adb337ca4aa68f384",
  "73a54e0a3f91a9665541576127f9910823dfd6b7", "315e41af13eb44622130e1c747706017d8b0e9d9",
  "db75391884d02c473678a033ce800c3b86216068", "b7965656fba0745c9ca7d38b902c005cb4b05b8c",
  "a6295aedbd404b5bdc5c8c1597bc4972dbb7bf6b", "541274c306f278edd9213a50a7a0f9edbf85cb2e",
  "2fe25f19f84ef25f1feab6fb77a8953b40c81bca", "5a98a6cff1bace72afeaa234151aaf450ff60361",
  "84cfe003f5a0306462685476aea9902e6ceed112", "809635ca2496be20e31e732f7b474c553be34f2e",
  "867a404d0421a2a886c9ada894adf812da03124d", "0c99fa307e78226cb66eee2225f1d74062e32016",
  "05f99e7e9b3904ab5ea2930ccc0a104e449bc8de", "7822d545fb52ca80774ddd7e980d06857970d637",
]);

test("after main's merge base, a commit changes both halves of a paired module or names the half it leaves", () => {
  assert.deepEqual(pairedChangeFindings(kernelHistoryCommits().filter((entry) => !unpairedBeforeTheRule.has(entry.sha))), []);
});
