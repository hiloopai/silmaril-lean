module

public import Silmaril.Logic.Hoare.Typed.Pointwise.Thms
public import Silmaril.Logic.Hoare.Function.Behavior

/-!
# Hoare logic for independently interpreted programs

An evaluator supplies boundary observations for code of any type.
There is no required instruction set, sequencing operation or lowering.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Implementation

open Typed Fragment Silmaril.Logic.Hoare.Function
universe u v

/-- The input and exit can contain an entire machine state. Use an
admitted subtype or report invalid invocations as faults. -/
structure Execution (P : Program) where
  Input : P.Input → Type u
  Exit : P.Input → P.Output → Type v
  eval {i o} : P.Code i o → Input i → Behavior (Exit i o)

namespace Execution

variable {P : Program} (M : Execution P)

@[implicit_reducible] def model : Pointwise P where
  State := M.Input
  Post i o := M.Input i → M.Exit i o → Prop
  valid c q x := (M.eval c x).liberal (q x)
  ends c x := (M.eval c x).progress

abbrev logic := M.model.logic

@[reducible] instance : HasHoareLogic P M := ⟨M.logic⟩

instance : PostMono M.logic where
  mono h e x hx := Behavior.all_mono _ _ _ (e x) (h x hx)

/-- Interpret existing, unindexed function values directly. -/
abbrev plain {C A B : Type*} (run : C → A → Behavior B) : Execution (Program.plain C) :=
  ⟨fun _ => A, fun _ _ => B, run⟩

/-- Supply the unique indices for code that does not determine them. -/
abbrev run {C : Type*} (M : Execution (Program.plain C)) (c : C) :=
  M.eval (i := ()) (o := ()) c

end Execution

variable {A B X Y U V : Type*}

/-- A reachable concrete return must decode. Every decoding must
be an abstract return. A trap and nonprogress are separate outcomes.
Input coverage ensures that no abstract input is silently lost. -/
structure Simulation (R : Representation A B X Y) (s : A → Behavior B) (t : X → Behavior Y) :
    Prop where
  input : ∀ a, R.encodable a
  returns : ∀ {a x y}, R.entry a x → Representation.exits t x y →
    R.accepts a (Representation.exits s a) x y
  fault : ∀ {a x}, R.entry a x → some .trap ∈ (t x).val.run → some .trap ∈ (s a).val.run
  nonprogress : ∀ {a x}, R.entry a x → none ∈ (t x).val.run → none ∈ (s a).val.run

/-- Compose through the same intermediate entry when decoding a return. -/
def chain (R : Representation A B X Y) (S : Representation X Y U V) :
    Representation A B U V where
  entry a u := ∃ x, R.entry a x ∧ S.entry x u
  decode a u v b := ∃ x y, R.entry a x ∧ S.entry x u ∧ S.decode x u v y ∧ R.decode a x y b

/-- A frame condition relates entry and exit, for example agreement
outside writable memory or preservation of a saved register. -/
def PreservesFrame (R : Representation A B X Y) (f : A → B → Prop) (g : X → Y → Prop) : Prop :=
  ∀ {a x y b}, R.entry a x → R.decode a x y b → f a b → g x y

end Silmaril.Logic.Hoare.Implementation
