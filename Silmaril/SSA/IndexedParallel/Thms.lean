module

public import Silmaril.SSA.IndexedParallel.Blocks
public import Silmaril.SSA.IndexedParallel.DataEquations
public import Silmaril.SSA.IndexedParallel.Group
public import Silmaril.SSA.IndexedParallel.Scope
public import Silmaril.SSA.IndexedParallel.Pairing
public import Silmaril.SSA.IndexedParallel.Profiles
import Silmaril.Proofs.SSA.IndexedParallel.Blocks

/-! # Indexed parallel syntax and equivalent presentations of native LetParIter

These last equations move a grouped continuation into the flat scope.
The effects of the branches remain parallel throughout.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

variable {l : Nat} {d : Fin l → Nat}

theorem map_groupBody (σ : P ⟶ Q) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr P Γ (scope β (fun i => result (block X p i))).2 B) :
    (groupBody β X p b).map σ = groupBody β X p (b.map σ) :=
  Proofs.map_groupBody σ X p b

theorem groupBody_congr [Subtyping τ] (z : ε) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b c : Expr P Γ (scope β (fun i => result (block X p i))).2 B) (h : Related z b c) :
    Related z (groupBody β X p b) (groupBody β X p c) :=
  .let₁ (.refl _) (.rename _ (unpack_congr z _ b c h))

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

theorem eval_groupBody (M : Model P) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr P Γ (scope β (fun i => result (block X p i))).2 B)
    (γ : CtxDen Γ) (ρ : BoundDen β) (x : TyDen (result X)) :
    M.eval (groupBody β X p b) γ (frame β X (ρ, x)) =
      M.eval b γ (frame β (fun i => result (block X p i)) (ρ, regroup X p x)) :=
  Proofs.eval_groupBody M X p b γ ρ x

theorem eval_letPar_group (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (p : (Σ i, Fin (d i)) ≃ Fin k) (b : Expr P Γ (scope β (fun i => result (block X p i))).2 B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar (fun i => result (block X p i))
      (fun i => gather (block X p i) (fun j => e (p ⟨i, j⟩))) b) γ ρ =
      M.eval (letPar X e (groupBody β X p b)) γ ρ :=
  Proofs.eval_letPar_group M X e p b γ ρ

theorem sat_groupBody_iff (M : Model P) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b c : Expr P Γ (scope β (fun i => result (block X p i))).2 B) :
    Sat M ⟨Γ, _, _, B, groupBody β X p b, groupBody β X p c⟩ ↔ Sat M ⟨Γ, _, _, B, b, c⟩ :=
  Proofs.sat_groupBody_iff M X p b c

end Silmaril.SSA.IndexedParallel
