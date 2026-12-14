module

public import Silmaril.Calculi.Forth.Control.Denotation.Handler.Defs
import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Handler

/-! # What the minimal handler assumes about faults -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation

open Elgot Isotope.LambdaSSA.Semantics
open scoped Elgot.Nondet

universe v
variable {α Φ W B : Type} {m : Type → Type v}

/-- The pointwise fallback is also the silent loop chosen by stateful iteration. -/
theorem bad_eq_bottom [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m] :
    (bad : StateT W m B) = ITree.Interpret.bottom :=
  Proofs.bad_eq_bottom

variable (input : Env α) (rel : Instr α Φ W)

/-- Under powerset interpretation the minimal handler supplies exactly
the successful replies of the original contract. -/
theorem mem_minimal (p : Prim Φ) (s : Store α W) (r : Effects.Reply (Cell α) W) :
    r ∈ₘ minimal input (powerset rel) p s ↔ ∃ t, r = .ok t ∧ spec input rel p s (.ok t) :=
  Proofs.mem_minimal input rel p s r

theorem minimal_exact :
    Exact (Forth.Denotation.support.spec (minimal input (powerset rel))) input rel := by
  intro p s t
  change .ok t ∈ₘ minimal input (powerset rel) p s ↔ _
  simp [mem_minimal]

/-- Least by inclusion among reply relations satisfying `Exact`. -/
theorem minimal_least {other : Spec α Φ W} (H : Exact other input rel)
    {p : Prim Φ} {s : Store α W} {r : Effects.Reply (Cell α) W}
    (hr : r ∈ₘ minimal input (powerset rel) p s) : other p s r := by
  obtain ⟨t, rfl, ht⟩ := (mem_minimal input rel p s r).mp hr
  exact (H p s t).mpr ht

end Silmaril.Calculi.Forth.Control.Denotation
