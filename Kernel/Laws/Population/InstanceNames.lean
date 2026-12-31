module

public import Kernel.Population.InstanceNames
import all Kernel.Population.InstanceNames

/-! # Laws of the population: the length of a started instance's name

`derivedInstanceId` spells a short text out and names a long one by its SHA-256. No digest is injective, so the law says
what a name still promises: two texts share one only where they are the same text, or where both are long and collide
under SHA-256, which it states of the two texts at hand, since some pair of texts always does. `Kernel.Laws.Population.derived_apart`
says the same of the identities of started instances.
-/

@[expose] public section

namespace Kernel.Laws.Population

open Kernel Kernel.Population

/-- Two different texts, both too long to be spelled out, have one SHA-256. -/
def Collide (text text' : String) : Prop :=
  text ≠ text' ∧ spelledNameBytes < text.utf8ByteSize ∧ spelledNameBytes < text'.utf8ByteSize ∧ sha256 text = sha256 text'

/-- A digest has 64 digits, whatever its text. -/
theorem sha256_length (text : String) : (sha256 text).toList.length = 64 := by
  simp [sha256, hexDigits, String.toList_ofList]

private theorem split_digest {lead digest digest' tail tail' : String}
    (sized : digest.toList.length = digest'.toList.length)
    (same : lead ++ (digest ++ tail) = lead ++ (digest' ++ tail')) : digest = digest' := by
  have lists := congrArg String.toList same
  simp only [String.toList_append] at lists
  exact String.toList_inj.mp (List.append_inj (List.append_cancel_left lists) sized).1

/-- Two texts, neither of which reads as a digest's form, have one name only if they are equal or collide. -/
theorem derivedInstanceId_apart {text text' : String} {deploymentId deploymentId' : Nat}
    (spelled : ∀ rest, text ≠ "start:sha256:" ++ rest) (spelled' : ∀ rest, text' ≠ "start:sha256:" ++ rest)
    (same : derivedInstanceId text deploymentId = derivedInstanceId text' deploymentId') :
    text = text' ∨ Collide text text' := by
  by_cases equal : text = text'
  · exact .inl equal
  unfold derivedInstanceId at same
  by_cases short : text.utf8ByteSize ≤ spelledNameBytes
  · rw [if_pos short] at same
    by_cases short' : text'.utf8ByteSize ≤ spelledNameBytes
    · rw [if_pos short'] at same
      exact .inl same
    · rw [if_neg short'] at same
      exact absurd same (spelled _)
  · rw [if_neg short] at same
    by_cases short' : text'.utf8ByteSize ≤ spelledNameBytes
    · rw [if_pos short'] at same
      exact absurd same.symm (spelled' _)
    · rw [if_neg short'] at same
      exact .inr ⟨equal, Nat.lt_of_not_le short, Nat.lt_of_not_le short',
        split_digest (by rw [sha256_length, sha256_length]) same⟩

/-- A text that is spelled out collides with none, so the law is not vacuous: short names are apart for certain. -/
theorem spelled_apart {text text' : String} (short : text.utf8ByteSize ≤ spelledNameBytes) : ¬ Collide text text' :=
  fun collides => absurd short (Nat.not_le_of_gt collides.2.1)

end Kernel.Laws.Population
