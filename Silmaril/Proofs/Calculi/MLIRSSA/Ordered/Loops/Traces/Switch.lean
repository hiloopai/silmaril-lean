module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Defs
public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

section Switch

open SSA.Indexed

open _root_.SSA (Tree)

variable {S : SSA.Sig} {E : Type} {R : E → Type}
  (I : SSA.Interp S (Tree.indexedElgotFreyd R)) {Γ : SSA.Ctx S} {C : S.Ty}

/-- The scrutinee of a compiled switch is a structural read with
one possible tag, even though the arms are computations. -/
private theorem case_one {A B : S.Ty} (v : SSA.Tm S .imp Γ (.sum A B))
    (l : SSA.Tm S .imp (A :: Γ) C) (r : SSA.Tm S .imp (B :: Γ) C) (d : I.ctx Γ)
    (x : I.ty A ⊕ I.ty B) (h : I.interp v d = Tree.ret x) :
    I.interp (.case v l r) d = Sum.elim (fun a => I.interp l (d, a)) (fun b => I.interp r (d, b)) x := by
  rw [SSA.Interp.interp]
  change Tree.bind (I.interp v d) (Sum.elim (fun a => I.interp l (d, a)) (fun b => I.interp r (d, b))) = _
  erw [h, Tree.ret_bind]; rfl

private theorem weakened {A B : S.Ty} (k : SSA.Tm S .imp (A :: Γ) C)
    (d : I.ctx Γ) (b : I.ty B) (a : I.ty A) :
    I.interp (k.wk₁ (C := B)) ((d, b), a) = I.interp k (d, a) := by
  rw [SSA.Tm.wk₁, I.interp_ren, I.ren_lift, I.ren_wk]
  rfl

private abbrev tag {n : Nat} (A : Fin n → S.Ty) (i : Fin n) (x : I.ty (A i)) : I.ty (sum.fold A) :=
  sum.tag (P := I.ty) Sum.inl Sum.inr A i x

private theorem nested (d : I.ctx Γ) :
    ∀ {n : Nat} (A : Fin n → S.Ty) (k : ∀ i, SSA.Tm S .imp (A i :: Γ) C)
      (i : Fin n) (x : I.ty (A i)),
      I.interp (sum.pack (P := fun a => SSA.Tm S .imp (a :: Γ) C)
        (.abort (.var .z)) Iter.arms A k) (d, tag I A i x) = I.interp (k i) (d, x)
  | 0, _, _, i, _ => Fin.elim0 i
  | 1, _, _, i, _ => by have := Fin.eq_zero i; subst i; rfl
  | _ + 2, A, k, i, x => by
    erw [Connective.pack, Iter.arms, case_one I _ _ _ _ (tag I A i x) (by
      erw [SSA.Interp.interp, I.var_z]
      rfl)]
    revert x
    refine Fin.cases ?_ (fun j => ?_) i
    · intro x
      exact weakened I (k 0) d (tag I A 0 x) x
    · intro x
      exact (weakened I _ d (tag I A j.succ x) (tag I (fun l => A l.succ) j x)).trans
        (nested d (fun l => A l.succ) (fun l => k l.succ) j x)

theorem select_eq {n : Nat} (d : I.ctx Γ) (A : Fin (n + 2) → S.Ty)
    (k : ∀ i, SSA.Tm S .imp (A i :: Γ) C) (v : SSA.Tm S .imp Γ (sum.fold A))
    (i : Fin (n + 2)) (x : I.ty (A i)) (h : I.interp v d = Tree.ret (sum.tag (P := I.ty) Sum.inl Sum.inr A i x)) :
    I.interp (Iter.cases A v k) d = I.interp (k i) (d, x) := by
  erw [Iter.cases, Connective.switch, case_one I _ _ _ _ _ h]
  clear h
  revert x
  refine Fin.cases ?_ (fun j => ?_) i
  · intro x; rfl
  · intro x; exact nested I d (fun l => A l.succ) (fun l => k l.succ) j x

end Switch

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
