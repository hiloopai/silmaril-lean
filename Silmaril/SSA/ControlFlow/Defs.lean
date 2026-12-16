module

public import Silmaril.Semantics.Region.Semantic.Defs

/-! Control flow at block boundaries. Membership in a region is
independent of the program's transition and halt relations. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region

/-- Adapters keep their native state, trace alphabet and terminal outcomes.
A step can represent one block or one instruction. -/
class BlockSemantics (G : Type*) (S L E H : outParam Type*) where
  system : G → TransitionSystem S L E H

instance {S L E H} : BlockSemantics (TransitionSystem S L E H) S L E H := ⟨id⟩

/-- Whenever a step exists, it fixes the trace and successor and rules
out a competing halt. Stuck states and halt-only states are allowed. -/
structure DeterministicSteps {S L E H : Type*} (T : TransitionSystem S L E H) : Prop where
  unique : ∀ {s es t fs u}, T.step s es t → T.step s fs u → es = fs ∧ t = u
  noHalt : ∀ {s es t k}, T.step s es t → ¬ T.halt s k

/-- A branch delivers exactly the argument type of its destination.
A constant family can carry a shared store instead. -/
abbrev Jump {L : Type*} (Args : L → Type*) := Sigma Args

/-- Resolve a computed address only when it has one declared binding.
The reader decodes the destination's argument packet from the current
store. Outward destinations can be included with their own signatures. -/
def destinations {P L : Type*} [DecidableEq P] (bindings : List (P × L)) (pc : P) : List L :=
  (bindings.filter (fun row => decide (row.1 = pc))).map Prod.snd

def dispatch? {P L S : Type*} [DecidableEq P] {Args : L → Type*}
    (bindings : List (P × L)) (read : (l : L) → S → Option (Args l))
    (target : Option P) (store : S) : Option (Jump Args) :=
  match target with
  | none => none
  | some pc => match destinations bindings pc with
    | [label] => (read label store).map (fun args => ⟨label, args⟩)
    | _ => none

structure BasicBlock {L : Type*} (Args : L → Type*) (E H : Type*) (l : L) where
  jump : Args l → List E → Jump Args → Prop
  halt : Args l → H → Prop

/-- A missing body has no step. It is an exit only when the region
policy places the destination outside support. -/
structure Blocks {L : Type*} (Args : L → Type*) (E H : Type*) where
  body : (l : L) → Option (BasicBlock Args E H l)

instance {L : Type*} {Args : L → Type*} {E H : Type*} :
    BlockSemantics (Blocks Args E H) (Jump Args) L E H where
  system table := {
    pc := Sigma.fst
    step := fun j es t => ∃ b, table.body j.1 = some b ∧ b.jump j.2 es t
    halt := fun j h => ∃ b, table.body j.1 = some b ∧ b.halt j.2 h }

/-- Deterministic silent block interpreter. Live packets and boundary
packets have separate types. A missing step is stuck, never a return. -/
structure Driver (A B L X : Type*) where
  label : A → L
  exit : B → X
  next : A → Option (A ⊕ B)

namespace Driver

variable {A B L X : Type*}

def internal : L ⊕ X → Prop
  | .inl _ => True
  | .inr _ => False

def system (d : Driver A B L X) : TransitionSystem (A ⊕ B) (L ⊕ X) Empty Empty where
  pc := Sum.map d.label d.exit
  step s es t := match s with
    | .inl a => es = [] ∧ d.next a = some t
    | .inr _ => False
  halt _ _ := False

instance : BlockSemantics (Driver A B L X) (A ⊕ B) (L ⊕ X) Empty Empty := ⟨system⟩

/-- Fuel counts whole steps. An absent result alone cannot distinguish
a short budget, divergence and a failed block operation. -/
def run (d : Driver A B L X) : Nat → A → Option B
  | 0, _ => none
  | n+1, a => match d.next a with
    | none => none
    | some (.inr b) => some b
    | some (.inl a') => d.run n a'

end Driver
end Silmaril.SSA.ControlFlow
