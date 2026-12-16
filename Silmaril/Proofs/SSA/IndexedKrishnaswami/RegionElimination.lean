module

public import Silmaril.SSA.IndexedKrishnaswami.ExitArm
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Elimination

/-! Transfer the continuation proof through Neel Krishnaswami's lexical translation. -/

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed

variable {S : Sig} {Γ J : Ctx S} {ε : Eff} {n : Nat}

private theorem tr_arms {a b : S.Ty} (l : Rgn S (a :: Γ) J) (r : Rgn S (b :: Γ) J) :
    LEqv (Lex.arms l r).tr (Lab.arms l.tr r.tr) := by
  simp only [Lex.arms, Rgn.tr, Rgn.tr_ren]
  exact (Tm.C_pure _ _).trans (labSwitch.fusion (.var .z) l.tr.wk₁ r.tr.wk₁)

private theorem tr_pack : ∀ {n} (A : Fin n → S.Ty)
    (k : ∀ i, Rgn S (A i :: Γ) J) (l : ∀ i, Reg S (A i :: Γ) (lty J)),
    (∀ i, LEqv (k i).tr (l i)) →
    LEqv (sum.pack (P := fun a => Rgn S (a :: Γ) J) (Rgn.abort (.var .z)) Lex.arms A k).tr
      (sum.pack (P := fun a => Reg S (a :: Γ) (lty J)) (.abort (.var .z)) Lab.arms A l)
  | 0, _, _, _, _ => Rgn.tr_abort _
  | 1, _, _, _, h => h 0
  | _ + 2, A, k, l, h => (tr_arms _ _).trans (.case_congr (.refl _) (h 0).wk₁
      (tr_pack (fun i => A i.succ) (fun i => k i.succ) (fun i => l i.succ) (fun i => h i.succ)).wk₁)

theorem tree_eta (A : Fin n → S.Ty) (v : Tm S ε Γ (sum.fold A)) (k : Rgn S (sum.fold A :: Γ) J) :
    Rgn.Eqv (Lex.cases A v (fun i => k.subst (Subst.wk.cons (Iter.inj A i (.var .z))))) (.let_ v k) := by
  let r := fun i => k.subst (Subst.wk.cons (Iter.inj A i (.var .z)))
  let l := fun i => k.tr.substTop (Iter.inj A i (.var .z))
  have h : ∀ i, LEqv (r i).tr (l i) := fun i => Rgn.tr_subst k _
  refine LEqv.trans ?_ (Tm.Cren_congr v (Ren.id Γ) (Elimination.lab_pack_eta A k.tr))
  rcases n with _ | _ | n
  · exact Tm.Cren_congr v _ (Rgn.tr_abort _)
  · exact Tm.Cren_congr v _ (h 0)
  · exact Tm.Cren_congr v _ (.case_congr (.refl _) (h 0).wk₁
      (tr_pack (fun i => A i.succ) (fun i => r i.succ) (fun i => l i.succ) (fun i => h i.succ)).wk₁)

theorem flat_eta {d : Dialect} (f : Form d n) (A : Fin n → S.Ty) (v : Atom d S Γ (sum.fold A))
    (k : Exit d S (sum.fold A :: Γ) J) :
    Rgn.Eqv (Exit.cases f A v (Exit.arm f A k)).expand.rgn (k.expand.rgn.subst₁ v.expand.tm) := by
  refine (Indexed.Ord.cases_rgn A v.expand (fun i => (Exit.arm f A k i).expand)).trans ?_
  simp only [Exit.arm_rgn]
  exact (tree_eta A v.expand.tm k.expand.rgn).trans (Rgn.let_beta _ _)

end Silmaril.Proofs.SSA.IndexedKrishnaswami
