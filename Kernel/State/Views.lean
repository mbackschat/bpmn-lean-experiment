module

public import Kernel.State.Failure
public import Kernel.IL.Types

/-! # Value views

What a site that expects a text, a Boolean, a number or a moment finds in a value: one owner per question, which names
every kind of `Value`, so a new kind answers here and not at each site. A site keeps its own failure for what it does
not take. A view never merges two answers a site gives apart: a site that needs a finer one gets it from its view, never
from a second look at the value. The features and `Kernel.Hooks` share it here because features never import each other,
through `Kernel.Hooks`, which re-exports it.
-/

public section

namespace Kernel

/-- A value where CIB casts to a String: `other` is every object the cast refuses. -/
inductive TextView where
  | text (value : String)
  | null
  | other

def Value.asText : Value → Except Failure TextView
  | .string value => .ok (.text value)
  | .null _ => .ok .null
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ | .opaque _ => .ok .other
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")

/-- A value where CIB expects a `Boolean`: `none` is every other object and `null`, which no such site tells apart. -/
def Value.asBool : Value → Except Failure (Option Bool)
  | .bool value => .ok (some value)
  | .null _ | .int _ _ | .decimal _ _ | .string _ | .stringList _ | .list _ | .map _ | .opaque _ => .ok none
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")

/-- A value where CIB reads a `Number`, or parses one from a String. -/
inductive NumberView where -- guard-exception(3): what a value answers to one question, not a copy of the syntax `JuelNode`.
  | integer (value : Int)
  | fixed (coefficient : Int) (scale : Nat)
  | text (value : String)
  | null
  | other

def Value.asNumber : Value → Except Failure NumberView
  | .int value _ => .ok (.integer value)
  | .decimal coefficient scale => .ok (.fixed coefficient scale)
  | .string value => .ok (.text value)
  | .null _ => .ok .null
  | .bool _ | .stringList _ | .list _ | .map _ | .opaque _ => .ok .other
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")

/-- A value where CIB reads a `Date`, or resolves one from a String. It is no `TextView`, although the two agree while no
Date is admitted: a site that waits for a moment must answer for an instant, and a site that casts to a String refuses
one. -/
inductive MomentView where
  | text (value : String)
  | null
  | other

def Value.asMoment : Value → Except Failure MomentView
  | .string value => .ok (.text value)
  | .null _ => .ok .null
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ | .opaque _ => .ok .other
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")

end Kernel
