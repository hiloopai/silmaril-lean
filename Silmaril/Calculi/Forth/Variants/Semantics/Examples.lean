module

public import Silmaril.Calculi.Forth.Variants.Semantics.Profiles
public import Silmaril.Calculi.Forth.Variants.Semantics.Powerset

/-! # Instances of the indexed institution and of Elgot transport -/

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory Elgot Institution
open scoped Elgot.Nondet

private def read : Program Int Device.Op := ⟨[], [.prim .key]⟩

-- A finite indexed observation, witnessed by the independent fault rule.
example (s : List Int) :
    (⟨s, {}⟩, .error .invalidOperand ⟨s, {}⟩) ∈
      (Device.model read).behavior (Dialect.indexed Effects.Support.identity) read.main := by
  apply (Device.mem_model read _ _).mpr
  apply (Device.indexed_exec_iff read _ _).mp
  exact ⟨1, .halt (.primError rfl)⟩

-- An infinite set of admissible replies need not be enumerated.
private def choices : Effects.PrimSpec Nat Unit Unit := fun _ st r =>
  (∃ n, r = .ok ⟨n :: st.stack, ()⟩) ∨ r = .error .invalidOperand st

private def pick : Program Nat Unit := ⟨[], [.prim ()]⟩

example (x : Nat) :
    Effects.Reply.ok ⟨[x], ()⟩ ∈ₘ
      iter (Indexed.stepM (Indexed.compile pick).dict (· != 0) (Denotation.relational choices))
        ((Indexed.compile pick).start ⟨[], ()⟩) := by
  rw [Indexed.compile_iter, Denotation.mem_code]
  exact ⟨2, .step (.primOk (.inl ⟨x, rfl⟩)) (.halt .done)⟩

example :
    Effects.Reply.error .invalidOperand ⟨[], ()⟩ ∈ₘ
      iter (Indexed.stepM (Indexed.compile pick).dict (· != 0) (Denotation.relational choices))
        ((Indexed.compile pick).start ⟨[], ()⟩) := by
  rw [Indexed.compile_iter, Denotation.mem_code]
  exact ⟨1, .halt (.primError (.inr rfl))⟩

-- The width-changing presentation arrow gives an actual transformation
-- on recursive program semantics in any chosen complete Elgot monad.
universe v

example (m : Type → Type v) [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    (w : Nat) (p : Concrete.Program) :
    let F := Dialect.lift Unit ⋙ Dialect.embed m
    (F.obj (Signed.source w p)).semantics ⟶
      rename (Signed.reduction w p).map ⋙ (F.obj (Signed.target w p)).semantics :=
  Dialect.transformation ((Dialect.lift Unit ⋙ Dialect.embed m).map (Signed.reduction w p))

end Silmaril.Calculi.Forth.Variants
