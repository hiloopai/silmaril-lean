module

public import Silmaril.SSA.IndexedKrishnaswami.FlatSubst
public import Silmaril.Proofs.SSA.IndexedKrishnaswami.Regions
public import Silmaril.Proofs.SSA.IndexedKrishnaswami.RegionSubst

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed
open SSA.Ord (Val Tmr Blk)

variable {S : Sig} {d : Dialect} {Γ Ξ Δ J : Ctx S} {A : S.Ty} {n : Nat}

theorem lift_subst (σ : AtomSubst d Γ Ξ) : (σ.lift (A := A)).toSubst = σ.toSubst.lift := by
  funext a x
  cases x with
  | z => rfl
  | s x =>
    simp only [AtomSubst.toSubst, AtomSubst.lift, Atom.expand_quote, Val.tm_ren, Subst.lift]

theorem atom_subst (σ : AtomSubst d Γ Ξ) (v : Atom d S Γ A) :
    (v.subst σ).expand.tm = v.expand.tm.subst σ.toSubst := by
  induction v generalizing Ξ <;>
    simp only [Atom.subst, Atom.expand, Val.tm, Indexed.Ord.tuple_tm, Indexed.Ord.inj_tm,
      Iter.tuple_subst, Iter.inj_subst, Tm.subst, Tm.up_pure, AtomSubst.toSubst, *]

private def flatCases (X : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold X))
    (k : ∀ i, Rgn S (X i :: Γ) J) : Rgn S Γ J :=
  sum.switch (Q := fun a => Rgn S (a :: Γ) J) Rgn.abort
    (fun x l => .case (.inl x) l (Rgn.abort (.var .z))) Rgn.case
    (Rgn.abort (.var .z)) Lex.arms X v k

private theorem flat_cases (X : Fin n → S.Ty) (v : Val S Γ (sum.fold X))
    (k : ∀ i, Tmr S (X i :: Γ) J) :
    (Indexed.Ord.cases X v k).rgn = flatCases X v.tm (fun i => (k i).rgn) := by
  unfold Indexed.Ord.cases flatCases
  exact switch_map (P := Val S Γ) (P' := Tm S .pure Γ)
    (Q := fun a => Tmr S (a :: Γ) J) (Q' := fun a => Rgn S (a :: Γ) J)
    (R := Tmr S Γ J) (R' := Rgn S Γ J) Val.tm (fun t => t.rgn) Tmr.rgn
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl arms_rgn X v k

private theorem flat_cases_subst (σ : Subst Γ Ξ) (X : Fin n → S.Ty)
    (v : Tm S .pure Γ (sum.fold X)) (k : ∀ i, Rgn S (X i :: Γ) J) :
    (flatCases X v k).subst σ = flatCases X (v.subst σ) (fun i => (k i).subst σ.lift) := by
  unfold flatCases
  exact switch_map (P := Tm S .pure Γ) (P' := Tm S .pure Ξ)
    (Q := fun a => Rgn S (a :: Γ) J) (Q' := fun a => Rgn S (a :: Ξ) J)
    (R := Rgn S Γ J) (R' := Rgn S Ξ J)
    (fun t => t.subst σ) (fun r => r.subst σ.lift) (fun r => r.subst σ)
    (fun _ => by simp [Rgn.subst, Rgn.abort, Tm.subst, Subst.lift])
    (fun _ _ => by simp [Rgn.subst, Rgn.abort, Tm.subst, Subst.lift])
    (fun _ _ _ => rfl)
    (by simp [Rgn.subst, Rgn.abort, Tm.subst, Subst.lift]) (arms_subst σ) X v k

theorem exit_subst (σ : AtomSubst d Γ Ξ) (t : Exit d S Γ J) :
    (t.subst σ).expand.rgn = t.expand.rgn.subst σ.toSubst := by
  induction t generalizing Ξ <;>
    simp only [Exit.subst, Exit.expand, Tmr.rgn, Rgn.subst, atom_subst, flat_cases,
      flat_cases_subst, lift_subst, *]

theorem block_subst (σ : AtomSubst d Γ Ξ) (b : Block d S Γ Δ J) :
    (b.subst σ).expand.rgn = b.expand.rgn.subst σ.toSubst := by
  induction b generalizing Ξ with
  | end_ t => exact exit_subst σ t
  | let_ v b ih =>
    change Rgn.let_ (v.subst σ).expand.tm (b.subst σ.lift).expand.rgn = _
    rw [atom_subst, ih, lift_subst]
    rfl
  | pop p v b ih =>
    change Rgn.let_ (.pop p (v.subst σ).expand.tm) (b.subst σ.lift).expand.rgn = _
    rw [atom_subst, ih, lift_subst]
    rfl
  | eop f v b ih =>
    change Rgn.let_ (.eop f (v.subst σ).expand.tm.up) (b.subst σ.lift).expand.rgn = _
    rw [atom_subst, ih, lift_subst, Tm.up_subst]
    rfl
  | letpair v b ih =>
    change Rgn.letpair (v.subst σ).expand.tm (b.subst σ.lift.lift).expand.rgn = _
    rw [atom_subst, ih, lift_subst, lift_subst]
    rfl

end Silmaril.Proofs.SSA.IndexedKrishnaswami
