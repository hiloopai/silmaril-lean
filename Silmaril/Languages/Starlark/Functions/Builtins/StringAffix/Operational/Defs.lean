module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringAffix.Defs
public import Silmaril.Languages.Starlark.Lists.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The candidate is a prefix or suffix of the selected bytes. -/
@[expose] def AffixTests (kind : StringAffix) (window candidate : List UInt8) (flag : Bool) : Prop :=
  flag = true ↔ match kind with
    | .prefix => candidate <+: window
    | .suffix => candidate <:+ window

inductive AffixAlternatives (kind : StringAffix) (window : List UInt8) :
    Nat → List Lists.Value → Except Error Bool → Prop where
  | empty (position : Nat) : AffixAlternatives kind window position [] (.ok false)
  | matched {position : Nat} {candidate : String} {rest : List Lists.Value} :
      AffixTests kind window candidate.toUTF8.toList true →
      AffixAlternatives kind window position (.string candidate :: rest) (.ok true)
  | skipped {position : Nat} {candidate : String} {rest : List Lists.Value} {out : Except Error Bool} :
      AffixTests kind window candidate.toUTF8.toList false →
      AffixAlternatives kind window (position + 1) rest out →
      AffixAlternatives kind window position (.string candidate :: rest) out
  | invalid {position : Nat} {candidate : Lists.Value} {rest : List Lists.Value} :
      (∀ text, candidate ≠ .string text) →
      AffixAlternatives kind window position (candidate :: rest)
        (.error (.stringAffixElementType kind position candidate))

inductive AffixPatterns (heap : Heap) (kind : StringAffix) (window : List UInt8) :
    Lists.Value → Except Error Bool → Prop where
  | single {candidate : String} {flag : Bool} :
      AffixTests kind window candidate.toUTF8.toList flag →
      AffixPatterns heap kind window (.string candidate) (.ok flag)
  | tupleError {address : Address} {error : Error} : heap.tupleFields address = .error error →
      AffixPatterns heap kind window (.tuple address) (.error error)
  | tuple {address : Address} {fields : List Lists.Value} {out : Except Error Bool} :
      heap.tupleFields address = .ok fields → AffixAlternatives kind window 0 fields out →
      AffixPatterns heap kind window (.tuple address) out
  | invalid {value : Lists.Value} : (∀ text, value ≠ .string text) → (∀ address, value ≠ .tuple address) →
      AffixPatterns heap kind window value (.error (.stringAffixType kind value))

abbrev StringAffixBounds (start : Bool) (length : Nat) : Option Lists.Value → Except Error Nat → Prop :=
  WindowBounds (.stringAffixBoundType start) (.stringAffixBoundOverflow start) length (if start then 0 else length)

inductive StringAffixQueries (heap : Heap) (kind : StringAffix) (receiver : String) (pattern : Lists.Value)
    (start stop : Option Lists.Value) : Except Error Bool → Prop where
  | startError {error : Error} : StringAffixBounds true receiver.toUTF8.size start (.error error) →
      StringAffixQueries heap kind receiver pattern start stop (.error error)
  | endError {first : Nat} {error : Error} : StringAffixBounds true receiver.toUTF8.size start (.ok first) →
      StringAffixBounds false receiver.toUTF8.size stop (.error error) →
      StringAffixQueries heap kind receiver pattern start stop (.error error)
  | checked {first last : Nat} {out : Except Error Bool} :
      StringAffixBounds true receiver.toUTF8.size start (.ok first) →
      StringAffixBounds false receiver.toUTF8.size stop (.ok last) →
      AffixPatterns heap kind (receiver.toUTF8.extract first last).toList pattern out →
      StringAffixQueries heap kind receiver pattern start stop out

/-- All method outcomes preserve the state reached by call preparation. -/
inductive StringAffixes (state : State) (kind : StringAffix) (receiver : String) (pattern : Lists.Value)
    (start stop : Option Lists.Value) : Outcome Lists.Value → Prop where
  | checked {out : Except Error Bool} : StringAffixQueries state.heap kind receiver pattern start stop out →
      StringAffixes state kind receiver pattern start stop
        (fromExcept (out.map fun flag => .scalar (.bool flag)) state)

end Silmaril.Languages.Starlark.Functions.Builtins
