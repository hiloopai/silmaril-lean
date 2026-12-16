module

public import Silmaril.SSA.IndexedConcurrent.Patterns
import Silmaril.Proofs.SSA.IndexedConcurrent.Unpack

/-!
# Destructuring laws for individual fields, the outer context and the region body
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ : Ctx S} {l : S.LTy} {n : Nat}

theorem pattern_outer {B : S.Ty} (A : Fin n → S.Ty) (x : Var Γ B) (γ : I.env Γ) (z : I.ty (product.fold A)) :
    I.var (SSA.Ord.Var.extL (Δ := bindings A) x) (patternEnv I A γ z) = I.var x γ :=
  Silmaril.Proofs.SSA.IndexedConcurrent.pattern_outer A x γ z

theorem pattern_field (A : Fin n → S.Ty) (i : Fin n) (γ : I.env Γ) (z : I.ty (product.fold A)) :
    I.var (field A i) (patternEnv I A γ z) = component I A i z :=
  Silmaril.Proofs.SSA.IndexedConcurrent.pattern_field A i γ z

theorem RControl.den_unpack (A : Fin n → S.Ty) (v : Expr d S .pure Γ (product.fold A))
    (r : RControl d I (SSA.Ord.ext Γ (bindings A)) l .reg) (γ : I.env Γ) :
    (RControl.unpack A v r).den γ = r.den (patternEnv I A γ (I.val v.expand γ)) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.den_unpack A v r γ

theorem CControl.den_unpack (A : Fin n → S.Ty) (v : Expr d S .pure Γ (product.fold A))
    (r : CControl d T (SSA.Ord.ext Γ (bindings A)) l .reg) (γ : I.env Γ) :
    (CControl.unpack A v r).den γ = r.den (patternEnv I A γ (I.val v.expand γ)) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.den_unpack A v r γ

end SSA.Indexed
