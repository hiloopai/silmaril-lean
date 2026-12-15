module

public import Silmaril.SSA.IndexedKrishnaswami.RegionRetract
public import Silmaril.SSA.Krishnaswami.Lex.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Ord.DC3.Thms
public import Silmaril.Proofs.SSA.IndexedKrishnaswami.Sums
public import Silmaril.Proofs.SSA.IndexedKrishnaswami.Map

@[expose] public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed
open SSA.Ord (Val Tmr)
variable {S : Sig} {Γ L : Ctx S} {ε : Eff} {n : Nat}

def treeSwitch : Switch sum (Tm S ε Γ) (fun a => Rgn S (a :: Γ) L) (Rgn S Γ L) where
  rel := Rgn.Eqv
  refl := Rgn.Eqv.refl
  trans := Rgn.Eqv.trans
  left := Tm.inl
  right := Tm.inr
  abort v := .let_ v (Rgn.abort (.var .z))
  one := Rgn.let_
  split := Rgn.case
  nil := Rgn.abort (.var .z)
  arms := Lex.arms
  run := Rgn.let_
  beta _ _ := Rgn.Eqv.refl _
  betaL := Rgn.case_inl
  betaR := Rgn.case_inr
  fusion v l r := (Rgn.case_bind v l r).symm

theorem arms_rgn {a b : S.Ty} (l : Tmr S (a :: Γ) L) (r : Tmr S (b :: Γ) L) :
    (Indexed.Ord.arms l r).rgn = Lex.arms l.rgn r.rgn := by
  simp only [Indexed.Ord.arms, Tmr.rgn, Val.tm, Tmr.rgn_ren_id, Lex.arms]

theorem cases_rgn : ∀ {n} (A : Fin n → S.Ty) (v : Val S Γ (sum.fold A))
    (k : ∀ i, Tmr S (A i :: Γ) L),
    Rgn.Eqv (Indexed.Ord.cases A v k).rgn (Lex.cases A v.tm (fun i => (k i).rgn))
  | 0, _, v, _ => by
      apply Rgn.Eqv.symm
      refine (Rgn.let_beta v.tm (Rgn.abort (.var .z))).trans (Rgn.Eqv.of_eq ?_)
      simp [Indexed.Ord.cases, Connective.switch, Tmr.rgn, Rgn.subst₁, Rgn.abort, Rgn.subst,
        Tm.subst, Subst.cons, Subst.lift]
      rfl
  | 1, _, v, k => Rgn.case_inl v.tm (k 0).rgn _
  | _ + 2, A, v, k => by
      apply Rgn.Eqv.of_eq
      exact congrArg (Rgn.case v.tm (k 0).rgn)
        (pack_map (P := fun a => Tmr S (a :: Γ) L) (Q := fun a => Rgn S (a :: Γ) L)
          (fun t => t.rgn) rfl arms_rgn (fun i => A i.succ) (fun i => k i.succ))

variable {B : S.Ty} (ℓ : Var L B)

theorem ren_occ {Γ Ξ : Ctx S} (t : Tmr S Γ L) (ρ : Ren Γ Ξ) :
    (t.ren (Ren.id L) ρ).Occ ℓ ↔ t.Occ ℓ := by
  induction t generalizing Ξ <;> simp only [Tmr.ren, Tmr.Occ, Ren.id, *]

theorem arms_occ : ∀ {n} (A : Fin n → S.Ty) (k : ∀ i, Tmr S (A i :: Γ) L),
    (sum.pack (P := fun a => Tmr S (a :: Γ) L) (.abort (.var .z)) Indexed.Ord.arms A k).Occ ℓ ↔
      ∃ i, (k i).Occ ℓ
  | 0, _, _ => by simp [Connective.pack, Tmr.Occ]
  | 1, _, _ => by simp [Connective.pack]; rfl
  | _ + 2, A, k => by
      rw [Fin.exists_fin_succ]
      exact or_congr (ren_occ ℓ (k 0) Ren.wk.lift) ((ren_occ ℓ _ Ren.wk.lift).trans
        (arms_occ (fun i => A i.succ) (fun i => k i.succ)))

theorem cases_occ : ∀ {n} (A : Fin n → S.Ty) (v : Val S Γ (sum.fold A))
    (k : ∀ i, Tmr S (A i :: Γ) L), (Indexed.Ord.cases A v k).Occ ℓ ↔ ∃ i, (k i).Occ ℓ
  | 0, _, _, _ => by simp [Indexed.Ord.cases, Connective.switch, Tmr.Occ]
  | 1, _, _, _ => by simp [Indexed.Ord.cases, Connective.switch, Tmr.Occ]; rfl
  | _ + 2, A, _, k => by
      rw [Fin.exists_fin_succ]
      simp only [Indexed.Ord.cases, Connective.switch, Tmr.Occ,
        arms_occ ℓ (fun i => A i.succ) (fun i => k i.succ)]

end Silmaril.Proofs.SSA.IndexedKrishnaswami
