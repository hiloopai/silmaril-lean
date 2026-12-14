module

public import Silmaril.Calculi.Forth.Control.Denotation.Handler.Defs

/-! # The chosen bottom and the least allowed primitive replies -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs

open Elgot Isotope.LambdaSSA.Semantics
open ITree.Interpret (bottom)
open scoped Elgot.Nondet

universe v
variable {α Φ W B : Type} {m : Type → Type v}

theorem bad_eq_bottom [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m] :
    (bad : StateT W m B) = bottom := by
  apply StateT.ext
  intro w
  rw [bottom, Elgot.StateT.run_iter]
  symm
  apply ITree.Interpret.iter_of_pure_self
  simp [Elgot.StateT.body, Elgot.StateT.distribute]

private theorem no_bottom (x : B) : ¬ x ∈ₘ (bottom : SetM B) := by
  rw [bottom, Nondet.mem_iter_iff]
  intro h
  generalize PUnit.unit = i at h
  induction h with
  | done ht => cases Nondet.mem_pure_iff.mp ht
  | more _ _ ih => exact ih

theorem mem_minimal (input : Env α) (rel : Instr α Φ W) (p : Prim Φ) (s : Store α W)
    (r : Effects.Reply (Cell α) W) :
    r ∈ₘ minimal input (powerset rel) p s ↔ ∃ t, r = .ok t ∧ spec input rel p s (.ok t) := by
  cases p with
  | stack op =>
    cases h : op.apply input s.stack <;>
      simp [minimal, spec, structural, h, Nondet.mem_pure_iff, no_bottom]
  | invoke f =>
    rcases s with ⟨_ | ⟨c, xs⟩, w⟩
    · simp [minimal, spec, no_bottom]
    cases c <;> simp [minimal, spec, no_bottom, -bind_pure_comp, Nondet.mem_bind_iff, Nondet.mem_pure_iff]
    exact exists_congr fun _ => exists_congr fun _ => and_comm

end Silmaril.Calculi.Forth.Control.Denotation.Proofs
