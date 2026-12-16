module

public import Silmaril.SSA.IndexedParallel.Datatypes

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Proofs

theorem map_letTuple (σ : P ⟶ Q) (X : Fin k → τ) (e : Expr P Γ β (result X))
    (b : Expr P Γ (scope β X).2 B) :
    (letTuple X e b).map σ = letTuple X (e.map σ) (b.map σ) := by
  match k with
  | 0 => exact congrArg (Expr.let₁ (e.map σ)) (map_unpack σ X b)
  | 1 => rfl
  | _+2 => exact congrArg (Expr.let₂ (e.map σ)) (map_unpack σ (Fin.tail X) b)

theorem map_tag (σ : P ⟶ Q) (X : Fin k → τ) (i : Fin k) (a : Expr P Γ β (X i)) :
    (tag X i a).map σ = tag X i (a.map σ) := by
  induction k using Nat.twoStepInduction with
  | zero => exact i.elim0
  | one => cases i using Fin.cases with
    | zero => rfl
    | succ j => exact j.elim0
  | more k _ ih => cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Expr.inr (ih (Fin.tail X) j a)

theorem map_dispatch (σ : P ⟶ Q) (X : Fin k → τ) (e : Expr P Γ β (choice X)) (b : Arms P Γ β X B) :
    (dispatch X e b).map σ = dispatch X (e.map σ) (fun i => (b i).map σ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 | 1 => rfl
    | _+2 =>
      let v : Expr P Γ (.snoc β (choice (Fin.tail X))) _ := ⟨_, LetParIter.Typing.newest⟩
      have he : (fun j => (tailArms X b j).map σ) = tailArms X (fun i => (b i).map σ) :=
        funext fun j => map_rename σ _ (b j.succ)
      exact congrArg (Expr.case (h := LetParIter.hasCase) (e.map σ) ((b 0).map σ))
        ((ih (Fin.tail X) v (tailArms X b)).trans (congrArg (dispatch (Fin.tail X) (v.map σ)) he))

variable [Subtyping τ]

theorem serial_congr (z : ε) (X : Fin k → τ) (e f : Branches P Γ β X)
    (h : ∀ i, Related z (e i) (f i)) : Related z (serial X e) (serial X f) := by
  induction k using Nat.twoStepInduction with
  | zero => exact .refl _
  | one => exact h 0
  | more k _ ih => exact .pair (h 0) (ih _ _ _ (fun i => h i.succ))

theorem letTuple_congr (z : ε) (X : Fin k → τ) (e f : Expr P Γ β (result X))
    (b c : Expr P Γ (scope β X).2 B) (h : Related z e f) (g : Related z b c) :
    Related z (letTuple X e b) (letTuple X f c) := by
  match k with
  | 0 => exact .let₁ h (unpack_congr z X b c g)
  | 1 => exact .let₁ h g
  | _+2 => exact .let₂ h (unpack_congr z (Fin.tail X) b c g)

theorem tag_congr (z : ε) (X : Fin k → τ) (i : Fin k) (a b : Expr P Γ β (X i))
    (h : Related z a b) : Related z (tag X i a) (tag X i b) := by
  induction k using Nat.twoStepInduction with
  | zero => exact i.elim0
  | one => cases i using Fin.cases with
    | zero => exact h
    | succ j => exact j.elim0
  | more k _ ih => cases i using Fin.cases with
    | zero => exact .inl h
    | succ j => exact .inr (ih (Fin.tail X) j a b h)

theorem dispatch_congr (z : ε) (X : Fin k → τ) (e f : Expr P Γ β (choice X)) (b c : Arms P Γ β X B)
    (h : Related z e f) (g : ∀ i, Related z (b i) (c i)) : Related z (dispatch X e b) (dispatch X f c) := by
  induction k generalizing n with
  | zero => exact .abort h
  | succ k ih =>
    match k with
    | 0 => exact .let₁ h (g 0)
    | 1 => exact .case h (g 0) (g 1)
    | _+2 =>
      let v : Expr P Γ (.snoc β (choice (Fin.tail X))) _ := ⟨_, LetParIter.Typing.newest⟩
      exact .case h (g 0) (ih (Fin.tail X) v v (tailArms X b) (tailArms X c)
        (.refl _) (fun i => .rename _ (g i.succ)))

end Proofs
end Silmaril.SSA.IndexedParallel
