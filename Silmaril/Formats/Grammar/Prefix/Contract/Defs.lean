module

public import Silmaril.Formats.Grammar.Prefix.Defs
public import Silmaril.Logic.Hoare.Bundle.Defs

/-! # Byte-prefix specifications as Hoare postconditions

The value can be a syntax tree or its semantics. Failure has no error
offset. The relation on successes is independent of the code.
-/

@[expose] public section

namespace Silmaril.Formats.Grammar.Prefix.Contract

open Tokenization (Bytes Family)
open Silmaril.Logic.Hoare

variable {α K : Type*}

abbrev Reply (α : Type*) := Option (α × Bytes)

/-- Every reported success is allowed. Rejection is unconstrained. -/
def sound (P : Spec α) (input : Bytes) (reply : Reply α) : Prop :=
  ∀ a rest, reply = some (a, rest) → P input a rest

/-- Every allowed value and remainder must be reported. This is stronger
than accepting some interpretation of an ambiguous input. -/
def complete (P : Spec α) (input : Bytes) (reply : Reply α) : Prop :=
  ∀ a rest, P input a rest → reply = some (a, rest)

/-- A postcondition usable even when a machine produces the reply. -/
def agrees (P : Spec α) (input : Bytes) (reply : Reply α) : Prop :=
  sound P input reply ∧ complete P input reply

/-- The same keyed Hoare judgments accept procedural specs or grammar
specs obtained with `Spec.ofPrefix`. -/
abbrev entries (ps : K → Parser α) (specs : K → Spec α) :=
  Bundle.calls (Bundle.functions Bytes (Reply α)).logic ps (fun _ => Set.univ)
    (fun k => agrees (specs k))

/-- A spec is itself a function from input to a predicate on values and
remainders. Compare that predicate to the independent semantic grammar.
This logical use of `functions` requires no decision procedure. -/
abbrev specEntries (specs : K → Spec α) (gs : K → Family α) :=
  Bundle.calls (Bundle.functions Bytes (α → Bytes → Prop)).logic specs (fun _ => Set.univ)
    (fun k input allowed => allowed = Spec.ofPrefix (gs k) input)

/-- Demand end of input after parsing once. No retry on a nonempty suffix. -/
def whole (p : Parser α) (input : Bytes) : Option α :=
  match p input with
  | some (a, []) => some a
  | _ => none

end Silmaril.Formats.Grammar.Prefix.Contract
