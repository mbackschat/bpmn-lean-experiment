module

/-! # Population: the length of a started instance's name

`Population.startedInstanceId` and `Population.cascadeInstanceId` spell what started an instance: the command, the
deployment, the start Event and, in a cascade, the throw with its own instance's name. A process that starts its
successor by a Signal would so carry every ancestor in its name, which grew until a start passed
`Bounds.instanceIdentityBytes` (OD14) and the chain ended with nobody told. `derivedInstanceId` ends the growth: a longer
text is named by its SHA-256 (FIPS 180-4).

The digest stands in the kernel, written out here and in `packages/kernel/src/population/instance-names.ts`, because a
name is made where the kernel runs and must be the same in both: the Temporal host names a start in Workflow code, which
may import no `node:crypto`. **This name rule is its only use.** It is no general facility: a digest of a deployment, a
command or a source is the harness's or the host's (`Kernel.Run`).
-/

public section

namespace Kernel.Population

/-- The eight words SHA-256 works on. -/
structure HashWords where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- The initial hash value (FIPS 180-4, 5.3.3). -/
def initialWords : HashWords :=
  { a := 0x6a09e667, b := 0xbb67ae85, c := 0x3c6ef372, d := 0xa54ff53a
    e := 0x510e527f, f := 0x9b05688c, g := 0x1f83d9ab, h := 0x5be0cd19 }

/-- The constants of the 64 rounds (FIPS 180-4, 4.2.2). -/
def roundConstants : List UInt32 :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotateRight (word bits : UInt32) : UInt32 := (word >>> bits) ||| (word <<< (32 - bits))

/-- One round over the words and the sixteen schedule words from this round's on, whose next one it computes
(FIPS 180-4, 6.2.2). -/
def hashRound (before : HashWords × List UInt32) (constant : UInt32) : HashWords × List UInt32 :=
  let w := before.1
  let schedule := before.2
  let word := schedule.getD 0 0
  let early := schedule.getD 1 0
  let late := schedule.getD 14 0
  let first := w.h + (rotateRight w.e 6 ^^^ rotateRight w.e 11 ^^^ rotateRight w.e 25) +
    ((w.e &&& w.f) ^^^ (~~~w.e &&& w.g)) + constant + word
  let second := (rotateRight w.a 2 ^^^ rotateRight w.a 13 ^^^ rotateRight w.a 22) +
    ((w.a &&& w.b) ^^^ (w.a &&& w.c) ^^^ (w.b &&& w.c))
  let next := word + (rotateRight early 7 ^^^ rotateRight early 18 ^^^ (early >>> 3)) + schedule.getD 9 0 +
    (rotateRight late 17 ^^^ rotateRight late 19 ^^^ (late >>> 10))
  ({ a := first + second, b := w.a, c := w.b, d := w.c, e := w.d + first, f := w.e, g := w.f, h := w.g },
    schedule.drop 1 ++ [next])

/-- `words` after one block of sixteen message words. -/
def hashBlock (words : HashWords) (block : List UInt32) : HashWords :=
  let after := (roundConstants.foldl hashRound (words, block)).1
  { a := words.a + after.a, b := words.b + after.b, c := words.c + after.c, d := words.d + after.d
    e := words.e + after.e, f := words.f + after.f, g := words.g + after.g, h := words.h + after.h }

/-- `bytes` with the padding to whole blocks of 64: the byte `0x80`, zeros and the length in bits as eight bytes
(FIPS 180-4, 5.1.1). -/
def paddedBytes (bytes : List UInt8) : List UInt8 :=
  let count := bytes.length
  bytes ++ [(0x80 : UInt8)] ++ List.replicate ((119 - count % 64) % 64) (0 : UInt8) ++
    ([7, 6, 5, 4, 3, 2, 1, 0] : List Nat).map fun place => UInt8.ofNat ((8 * count) >>> (8 * place))

/-- The big-endian words of `bytes`, four each. -/
def messageWords : List UInt8 → List UInt32
  | first :: second :: third :: fourth :: rest =>
    ((first.toUInt32 <<< 24) ||| (second.toUInt32 <<< 16) ||| (third.toUInt32 <<< 8) ||| fourth.toUInt32) ::
      messageWords rest
  | _ => []

/-- The eight lower-case hexadecimal digits of `word`. -/
def hexDigits (word : UInt32) : List Char :=
  ([28, 24, 20, 16, 12, 8, 4, 0] : List UInt32).map fun shift => Nat.digitChar ((word >>> shift) &&& 15).toNat

/-- The SHA-256 of `text`'s UTF-8 bytes as 64 lower-case hexadecimal digits. -/
def sha256 (text : String) : String :=
  let message := messageWords (paddedBytes text.toUTF8.data.toList)
  let words := (List.range (message.length / 16)).foldl
    (fun words index => hashBlock words ((message.drop (16 * index)).take 16)) initialWords
  String.ofList (hexDigits words.a ++ hexDigits words.b ++ hexDigits words.c ++ hexDigits words.d ++
    hexDigits words.e ++ hexDigits words.f ++ hexDigits words.g ++ hexDigits words.h)

/-- The UTF-8 bytes up to which a started instance's name is spelled out: enough for a person to read which command
started it, where and after which throw, and with room below it for the names of the instances it calls. -/
def spelledNameBytes : Nat := 255

/-- The name of the instance that `spelled` says what started it, at a start of the deployment `deploymentId`: that text
while it has at most `spelledNameBytes` bytes, else `start:sha256:<SHA-256 of the text>:<len>:<deploymentId>`. The two
forms never meet, since a spelled one goes on after `start:` with a length. It is a function of the text alone, so a
retried command finds the same instance and no order of steps changes a name; two texts share one only where their
SHA-256 does (`Laws.Population.derived_apart`). -/
def derivedInstanceId (spelled : String) (deploymentId : Nat) : String :=
  if spelled.utf8ByteSize ≤ spelledNameBytes then spelled
  else
    "start:sha256:" ++ (sha256 spelled ++
      s!":{(toString deploymentId).utf8ByteSize}:{toString deploymentId}")

end Kernel.Population
