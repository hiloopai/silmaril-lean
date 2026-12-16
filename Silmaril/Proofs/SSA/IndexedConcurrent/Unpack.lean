module

public import Silmaril.SSA.IndexedConcurrent.Patterns

/-!
# Projection from a binding telescope over a nominal environment
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {l : S.LTy}

theorem pattern_outer {Γ : Ctx S} {B : S.Ty} : ∀ {n} (A : Fin n → S.Ty) (x : Var Γ B)
    (γ : I.env Γ) (z : I.ty (SSA.Indexed.product.fold A)),
    I.var (SSA.Ord.Var.extL (Δ := bindings A) x) (patternEnv I A γ z) = I.var x γ
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | 2, _, _, _, _ => rfl
  | _ + 3, A, x, γ, z =>
    pattern_outer (Γ := SSA.Indexed.product.fold (fun i => A i.succ) :: A 0 :: Γ)
      (fun i => A i.succ) (.s (.s x)) ((γ, z.1), z.2) z.2

theorem pattern_field {Γ : Ctx S} : ∀ {n} (A : Fin n → S.Ty) (i : Fin n) (γ : I.env Γ) (z : I.ty (SSA.Indexed.product.fold A)),
    I.var (field A i) (patternEnv I A γ z) = component I A i z
  | 0, _, i, _, _ => Fin.elim0 i
  | 1, _, i, _, _ => Fin.cases rfl (fun j => Fin.elim0 j) i
  | 2, _, i, _, _ => Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  | _ + 3, A, i, γ, z => Fin.cases
      (pattern_outer (Γ := SSA.Indexed.product.fold (fun u => A u.succ) :: A 0 :: Γ)
        (fun j => A j.succ) (.s .z) ((γ, z.1), z.2) z.2)
      (fun j => pattern_field (Γ := SSA.Indexed.product.fold (fun u => A u.succ) :: A 0 :: Γ)
        (fun k => A k.succ) j ((γ, z.1), z.2) z.2) i

theorem RControl.den_unpack {Γ : Ctx S} : ∀ {n} (A : Fin n → S.Ty) (v : Expr d S .pure Γ (SSA.Indexed.product.fold A))
    (r : RControl d I (SSA.Ord.ext Γ (bindings A)) l .reg) (γ : I.env Γ),
    (RControl.unpack A v r).den γ = r.den (patternEnv I A γ (I.val v.expand γ))
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | 2, _, _, _, _ => rfl
  | _ + 3, A, v, r, γ => by
    let z := I.val v.expand γ
    have h := RControl.den_unpack (Γ := SSA.Indexed.product.fold (fun i => A i.succ) :: A 0 :: Γ)
      (fun i => A i.succ) (.var .z) r ((γ, z.1), z.2)
    simp only [Expr.expand, Model.val, Model.var] at h
    exact h

theorem CControl.den_unpack {Γ : Ctx S} : ∀ {n} (A : Fin n → S.Ty) (v : Expr d S .pure Γ (SSA.Indexed.product.fold A))
    (r : CControl d T (SSA.Ord.ext Γ (bindings A)) l .reg) (γ : I.env Γ),
    (CControl.unpack A v r).den γ = r.den (patternEnv I A γ (I.val v.expand γ))
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | 2, _, _, _, _ => rfl
  | _ + 3, A, v, r, γ => by
    let z := I.val v.expand γ
    have h := CControl.den_unpack (Γ := SSA.Indexed.product.fold (fun i => A i.succ) :: A 0 :: Γ)
      (fun i => A i.succ) (.var .z) r ((γ, z.1), z.2)
    simp only [Expr.expand, Model.val, Model.var] at h
    exact h

end Silmaril.Proofs.SSA.IndexedConcurrent
