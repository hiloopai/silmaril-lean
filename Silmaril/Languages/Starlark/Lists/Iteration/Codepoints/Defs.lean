module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- A variable-width cursor. `bytesLeft` is a termination measure, not the
number of values that a consumer will visit. -/
structure RuneCursor where
  source : ByteArray
  offset : Nat

def RuneCursor.bytesLeft (cursor : RuneCursor) : Nat := cursor.source.size - cursor.offset

def RuneCursor.advance (cursor : RuneCursor) : Option (Char × RuneCursor) :=
  if cursor.offset < cursor.source.size then
    match cursor.source.utf8DecodeChar? cursor.offset with
    | some c => some (c, { cursor with offset := cursor.offset + c.utf8Size })
    | none => some ('�', { cursor with offset := cursor.offset + 1 })
  else none

theorem RuneCursor.advance_decreases {cursor rest : RuneCursor} {c : Char}
    (step : cursor.advance = some (c, rest)) : rest.bytesLeft < cursor.bytesLeft := by
  unfold RuneCursor.advance at step
  split at step <;> try contradiction
  rename_i inBounds
  split at step
  · have positive := c.utf8Size_pos
    cases step
    simp only [RuneCursor.bytesLeft]
    omega
  · cases step
    simp only [RuneCursor.bytesLeft]
    omega

def runeValue (ordinal : Bool) (c : Char) : Value :=
  if ordinal then .scalar (.int c.toNat) else .string (String.singleton c)

/-- A reached rune as text is nonempty even when it encodes NUL. -/
def runeTruth (ordinal : Bool) (c : Char) : Bool := !ordinal || c.toNat != 0

def RuneCursor.collect (ordinal : Bool) (cursor : RuneCursor) : List Value := go cursor []
where
  go (cursor : RuneCursor) (reversed : List Value) : List Value :=
    match _read : cursor.advance with
    | none => reversed.reverse
    | some (c, rest) => go rest (runeValue ordinal c :: reversed)
  termination_by cursor.bytesLeft
  decreasing_by exact cursor.advance_decreases _read

def RuneCursor.test (ordinal stop : Bool) (cursor : RuneCursor) : Bool :=
  match _read : cursor.advance with
  | none => !stop
  | some (c, rest) => if runeTruth ordinal c = stop then stop else rest.test ordinal stop
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases _read

/-- Canonical scalar encodings, not successful calls to the decoder, define
valid prefixes. This also distinguishes an encoded RuneError from a fault. -/
def RunePrefix (cursor : RuneCursor) (c : Char) : Prop :=
  ∃ tail : ByteArray, cursor.source.extract cursor.offset cursor.source.size =
    (String.utf8EncodeChar c).toByteArray ++ tail

inductive RuneSteps (cursor : RuneCursor) : Option (Char × RuneCursor) → Prop where
  | exhausted : cursor.source.size ≤ cursor.offset → RuneSteps cursor none
  | scalar {c : Char} : cursor.offset < cursor.source.size → RunePrefix cursor c →
      RuneSteps cursor (some (c, { cursor with offset := cursor.offset + c.utf8Size }))
  | malformed : cursor.offset < cursor.source.size → (∀ c, ¬ RunePrefix cursor c) →
      RuneSteps cursor (some ('�', { cursor with offset := cursor.offset + 1 }))

inductive RuneCollects (ordinal : Bool) : RuneCursor → List Value → Prop where
  | done {cursor} : RuneSteps cursor none → RuneCollects ordinal cursor []
  | next {cursor rest c values} : RuneSteps cursor (some (c, rest)) → RuneCollects ordinal rest values →
      RuneCollects ordinal cursor (runeValue ordinal c :: values)

inductive RuneTests (ordinal stop : Bool) : RuneCursor → Bool → Prop where
  | done {cursor} : RuneSteps cursor none → RuneTests ordinal stop cursor (!stop)
  | decisive {cursor rest c} : RuneSteps cursor (some (c, rest)) → runeTruth ordinal c = stop →
      RuneTests ordinal stop cursor stop
  | next {cursor rest c out} : RuneSteps cursor (some (c, rest)) → runeTruth ordinal c ≠ stop →
      RuneTests ordinal stop rest out → RuneTests ordinal stop cursor out

end Silmaril.Languages.Starlark.Lists.Iteration
