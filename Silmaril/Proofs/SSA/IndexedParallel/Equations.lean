module

public import Silmaril.SSA.IndexedParallel.Defs

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Proofs

omit [TypeFormers τ] in
theorem scope_length (β : BoundCtx τ n) (X : Fin k → τ) : (scope β X).1 = n + k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change (scope (.snoc β (X 0)) (Fin.tail X)).1 = _
    rw [ih]
    omega

theorem gather_pure (z : ε) (X : Fin k → τ) (e : Branches P Γ β X)
    (h : ∀ i, Parallel.Pure z (e i).term) : Parallel.Pure z (gather X e).term := by
  induction k using Nat.twoStepInduction with
  | zero => exact .unit
  | one => exact h 0
  | more k _ ih => exact .par (h 0) (ih (Fin.tail X) (Fin.tail e) (fun i => h i.succ))

variable [Subtyping τ]

theorem gather_congr (z : ε) (X : Fin k → τ) (e f : Branches P Γ β X)
    (h : ∀ i, Related z (e i) (f i)) : Related z (gather X e) (gather X f) := by
  induction k using Nat.twoStepInduction with
  | zero => exact .refl _
  | one => exact h 0
  | more k _ ih => exact .par (h 0) (ih _ _ _ (fun i => h i.succ))

theorem gather_serial (z : ε) (X : Fin k → τ) (e : Branches P Γ β X)
    (h : ∀ i, Parallel.Pure z (e i).term) : Related z (gather X e) (serial X e) := by
  induction k using Nat.twoStepInduction with
  | zero | one => exact .refl _
  | more k _ ih =>
    have hp := gather_pure z (Fin.tail X) (Fin.tail e) (fun i => h i.succ)
    exact .trans (.purePair (h 0) hp _ _) (.pair (.refl _) (ih _ _ (fun i => h i.succ)))

theorem unpack_congr (z : ε) (X : Fin k → τ) (b c : Expr P Γ (scope β X).2 B)
    (h : Related z b c) : Related z (unpack β X b) (unpack β X c) := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => exact .rename _ h
  | one => exact h
  | more k _ ih => exact .let₂ (.refl _) (.rename _ (ih (Fin.tail X) b c h))

theorem letPar_congr (z : ε) (X : Fin k → τ) (e f : Branches P Γ β X)
    (b c : Expr P Γ (scope β X).2 B) (h : ∀ i, Related z (e i) (f i)) (g : Related z b c) :
    Related z (letPar X e b) (letPar X f c) := by
  match k with
  | 0 => exact g
  | 1 => exact .let₁ (h 0) g
  | _+2 => exact .let₂ (gather_congr z X e f h) (unpack_congr z (Fin.tail X) b c g)

end Proofs
end Silmaril.SSA.IndexedParallel
