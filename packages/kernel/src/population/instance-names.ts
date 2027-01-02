/**
 * Population: the length of a started instance's name, transcribed from `Kernel/Population/InstanceNames.lean`.
 *
 * `startedInstanceId` and `cascadeInstanceId` spell what started an instance: the command, the deployment, the start
 * Event and, in a cascade, the throw with its own instance's name. A process that starts its successor by a Signal would
 * so carry every ancestor in its name, which grew until a start passed `Bounds.instanceIdentityBytes` (OD14) and the
 * chain ended with nobody told. `derivedInstanceId` ends the growth: a longer text is named by its SHA-256 (FIPS 180-4).
 *
 * The digest stands in the kernel, written out here and in Lean, because a name is made where the kernel runs and must be
 * the same in both: the Temporal host names a start in Workflow code, which may import no `node:crypto`. **This name rule
 * is its only use.** It is no general facility: a digest of a deployment, a command or a source is the harness's or the
 * host's.
 */
import { utf8ByteSize } from "../il/types.js";

/** The initial hash value (FIPS 180-4, 5.3.3). */
const initialWords: readonly number[] =
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/** The constants of the 64 rounds (FIPS 180-4, 4.2.2). */
const roundConstants: readonly number[] = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const rotateRight = (word: number, bits: number): number => (word >>> bits) | (word << (32 - bits));

/** The UTF-8 bytes of `text`, counted as `utf8ByteSize` counts them: a lone surrogate as its replacement character. */
function utf8Bytes(text: string): number[] {
  const bytes: number[] = [];
  for (const char of text) {
    const read = char.codePointAt(0) ?? 0;
    const point = read >= 0xd800 && read <= 0xdfff ? 0xfffd : read;
    if (point < 0x80) bytes.push(point);
    else if (point < 0x800) bytes.push(0xc0 | (point >> 6), 0x80 | (point & 63));
    else if (point < 0x10000) bytes.push(0xe0 | (point >> 12), 0x80 | ((point >> 6) & 63), 0x80 | (point & 63));
    else bytes.push(0xf0 | (point >> 18), 0x80 | ((point >> 12) & 63), 0x80 | ((point >> 6) & 63), 0x80 | (point & 63));
  }
  return bytes;
}

/**
 * The big-endian words of `bytes` padded to whole blocks of 64: the byte `0x80`, zeros and the length in bits as eight
 * bytes (FIPS 180-4, 5.1.1).
 */
function messageWords(bytes: readonly number[]): number[] {
  const count = bytes.length;
  const padded = [...bytes, 0x80, ...Array.from({ length: (119 - count % 64) % 64 }, () => 0),
    ...[7, 6, 5, 4, 3, 2, 1, 0].map((place) => Math.floor(8 * count / 2 ** (8 * place)) & 0xff)];
  const words: number[] = [];
  for (let at = 0; at < padded.length; at += 4) {
    words.push(padded.slice(at, at + 4).reduce((word, byte) => (word << 8) | byte, 0));
  }
  return words;
}

/** `words` after one block of sixteen message words (FIPS 180-4, 6.2.2); `schedule` holds the sixteen from each round's on. */
function hashBlock(words: readonly number[], block: readonly number[]): number[] {
  let [a = 0, b = 0, c = 0, d = 0, e = 0, f = 0, g = 0, h = 0] = words;
  const schedule = [...block];
  for (const constant of roundConstants) {
    const [word = 0, early = 0] = schedule;
    const late = schedule[14] ?? 0;
    const first = (h + (rotateRight(e, 6) ^ rotateRight(e, 11) ^ rotateRight(e, 25)) + ((e & f) ^ (~e & g)) + constant + word) | 0;
    const second = ((rotateRight(a, 2) ^ rotateRight(a, 13) ^ rotateRight(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) | 0;
    schedule.push((word + (rotateRight(early, 7) ^ rotateRight(early, 18) ^ (early >>> 3)) + (schedule[9] ?? 0) +
      (rotateRight(late, 17) ^ rotateRight(late, 19) ^ (late >>> 10))) | 0);
    schedule.shift();
    [a, b, c, d, e, f, g, h] = [(first + second) | 0, a, b, c, (d + first) | 0, e, f, g];
  }
  return [a, b, c, d, e, f, g, h].map((word, index) => (word + (words[index] ?? 0)) | 0);
}

/** The SHA-256 of `text`'s UTF-8 bytes as 64 lower-case hexadecimal digits. */
export function sha256(text: string): string {
  const message = messageWords(utf8Bytes(text));
  let words: readonly number[] = initialWords;
  for (let at = 0; at < message.length; at += 16) words = hashBlock(words, message.slice(at, at + 16));
  return words.map((word) => (word >>> 0).toString(16).padStart(8, "0")).reduce((digits, word) => digits + word);
}

/**
 * The UTF-8 bytes up to which a started instance's name is spelled out: enough for a person to read which command started
 * it, where and after which throw, and with room below it for the names of the instances it calls.
 */
export const spelledNameBytes = 255;

/**
 * The name of the instance that `spelled` says what started it, at a start of the deployment `deploymentId`: that text
 * while it has at most `spelledNameBytes` bytes, else `start:sha256:<SHA-256 of the text>:<len>:<deploymentId>`. The two
 * forms never meet, since a spelled one goes on after `start:` with a length. It is a function of the text alone, so a
 * retried command finds the same instance and no order of steps changes a name; two texts share one only where their
 * SHA-256 does.
 */
export function derivedInstanceId(spelled: string, deploymentId: number): string {
  if (utf8ByteSize(spelled) <= spelledNameBytes) return spelled;
  const deployment = String(deploymentId);
  return `start:sha256:${sha256(spelled)}:${utf8ByteSize(deployment)}:${deployment}`;
}
