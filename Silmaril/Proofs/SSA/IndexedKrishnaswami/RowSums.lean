module

public import Silmaril.SSA.IndexedKrishnaswami.AdditiveRows
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Stoup

/-! Native EEC† proofs by specialization at each leaf of a two-level coproduct. -/

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.RowSums

open _root_.SSA (Sig)
open SSA.EEC (VTy Ctx Val Cmp Subst Stoup Side VEq CEq)
open SSA.Indexed.EEC

variable {S : Sig} {Γ Ξ : Ctx S} {Δ : Stoup S} {n m : Nat} {w : Fin m → Nat} (U : Side S)

section Values

variable {C : VTy S.Base} (A : Fin n → VTy S.Base) (e : (Σ i, Fin (w i)) ≃ Fin n)

-- Require the local comparison under substitution. Intermediate sum binders
-- can then weaken the arms without imposing stability on the side condition.
private theorem varms_congr {a b : VTy S.Base}
    {k k' : Val S (a :: Γ) C} {r r' : Val S (b :: Γ) C}
    (h : ∀ Ξ (σ : Subst (a :: Γ) Ξ), VEq U (k.subst σ) (k'.subst σ))
    (g : ∀ Ξ (σ : Subst (b :: Γ) Ξ), VEq U (r.subst σ) (r'.subst σ))
    (σ : Subst (.sum a b :: Γ) Ξ) : VEq U ((varms k r).subst σ) ((varms k' r').subst σ) := by
  simp only [varms, Val.subst, Val.wk₁, Val.subst_ren]
  exact .case_congr (.refl _) (h _ _) (g _ _)

private theorem arms_congr : ∀ {l} (B : Fin l → VTy S.Base) (k r : ∀ i, Val S (B i :: Γ) C),
    (∀ i Ξ (σ : Subst (B i :: Γ) Ξ), VEq U ((k i).subst σ) ((r i).subst σ)) →
    ∀ Ξ (σ : Subst (sum.fold B :: Γ) Ξ),
    VEq U ((sum.pack (P := fun a => Val S (a :: Γ) C) (.abort (.var .z)) varms B k).subst σ)
      ((sum.pack (P := fun a => Val S (a :: Γ) C) (.abort (.var .z)) varms B r).subst σ)
  | 0, _, _, _, _, _, _ => .refl _
  | 1, _, _, _, h, _, σ => h 0 _ σ
  | _ + 2, B, k, r, h, _, σ => varms_congr U (h 0)
      (arms_congr (fun i => B i.succ) (fun i => k i.succ) (fun i => r i.succ) (fun i => h i.succ)) σ

private theorem cases_congr {v v' : Val S Γ (sum.fold A)} (h : VEq U v v')
    {k r : ∀ i, Val S (A i :: Γ) C}
    (hr : ∀ i Ξ (σ : Subst (A i :: Γ) Ξ), VEq U ((k i).subst σ) ((r i).subst σ)) :
    VEq U (vcases A v k) (vcases A v' r) := by
  have hk (i) : VEq U (k i) (r i) := by simpa only [Val.subst_id] using hr i _ (Subst.id _)
  rcases n with _ | _ | n
  · exact .abort_congr h
  · exact .let_congr h (hk 0)
  · have ht := arms_congr U (fun i => A i.succ) (fun i => k i.succ)
      (fun i => r i.succ) (fun i => hr i.succ) _ (Subst.id _)
    simp only [Val.subst_id] at ht
    exact .case_congr h (hk 0) ht

private theorem sum_ext (k r : Val S (sum.fold A :: Γ) C)
    (h : ∀ i Ξ (σ : Subst (A i :: Γ) Ξ), VEq U ((k.substTop (inj A i (.var .z))).subst σ)
      ((r.substTop (inj A i (.var .z))).subst σ))
    (v : Val S Γ (sum.fold A)) : VEq U (k.subst₁ v) (r.subst₁ v) :=
  (vcases_eta U A v k).symm.trans ((cases_congr U A (.refl v) h).trans (vcases_eta U A v r))

private theorem nestArm_at (i : Fin m) (j : Fin (w i)) :
    nestArm (Ξ := Γ) A e (e ⟨i, j⟩) = inj (sum.rows A e) i (inj (fun k => A (e ⟨i, k⟩)) j (.var .z)) :=
  Equiv.piCongrLeft_apply_apply _ e _ ⟨i, j⟩

theorem nestSum_inj (i : Fin m) (j : Fin (w i)) (v : Val S Γ (A (e ⟨i, j⟩))) :
    VEq U (nestSum A e (inj A (e ⟨i, j⟩) v)) (inj (sum.rows A e) i (inj (fun k => A (e ⟨i, k⟩)) j v)) := by
  have h := vcases_inj U A (e ⟨i, j⟩) v (nestArm A e)
  simpa only [nestSum, nestArm_at, Val.subst₁, inj_subst, Val.subst, Subst.cons] using h

theorem flattenSum_inj (i : Fin m) (j : Fin (w i)) (v : Val S Γ (A (e ⟨i, j⟩))) :
    VEq U (flattenSum A e (inj (sum.rows A e) i (inj (fun k => A (e ⟨i, k⟩)) j v))) (inj A (e ⟨i, j⟩) v) := by
  unfold flattenSum
  refine (vcases_inj U _ i _ _).trans ?_
  simp only [Val.subst₁, vcases_subst, inj_subst, Val.subst, Subst.cons, Subst.lift]
  refine (vcases_inj U _ j _ _).trans ?_
  simp only [Val.subst₁, inj_subst, Val.subst, Subst.cons]
  exact .refl _

theorem nestSum_subst (σ : Subst Γ Ξ) (v : Val S Γ (sum.fold A)) :
    (nestSum A e v).subst σ = nestSum A e (v.subst σ) := by
  simp only [nestSum, vcases_subst]
  apply congrArg _ (funext fun a => ?_)
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
  simp only [nestArm_at, inj_subst, Val.subst, Subst.lift]

theorem flattenSum_subst (σ : Subst Γ Ξ) (v : Val S Γ (sum.fold (sum.rows A e))) :
    (flattenSum A e v).subst σ = flattenSum A e (v.subst σ) := by
  simp only [flattenSum, vcases_subst, inj_subst, Val.subst, Subst.lift]

theorem nestSum_congr {v v' : Val S Γ (sum.fold A)} (h : VEq U v v') :
    VEq U (nestSum A e v) (nestSum A e v') :=
  cases_congr U A h (fun _ _ _ => .refl _)

theorem flattenSum_congr {v v' : Val S Γ (sum.fold (sum.rows A e))} (h : VEq U v v') :
    VEq U (flattenSum A e v) (flattenSum A e v') :=
  cases_congr U (sum.rows A e) h (fun _ _ _ => .refl _)

theorem flatten_nestSum (v : Val S Γ (sum.fold A)) :
    VEq U (flattenSum A e (nestSum A e v)) v := by
  have h := sum_ext U A (flattenSum A e (nestSum A e (.var .z))) (.var .z) (v := v)
  simp only [Val.subst₁, Val.substTop, flattenSum_subst, nestSum_subst, inj_subst, Val.subst, Subst.cons] at h
  apply h
  intro k Ξ σ
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
  exact (flattenSum_congr U A e (nestSum_inj U A e i j _)).trans (flattenSum_inj U A e i j _)

private theorem nest_flattenSum_row (i : Fin m) (v : Val S Γ (sum.rows A e i)) :
    VEq U (nestSum A e (flattenSum A e (inj (sum.rows A e) i v))) (inj (sum.rows A e) i v) := by
  have h := sum_ext U (fun k => A (e ⟨i, k⟩)) (nestSum A e (flattenSum A e (inj (sum.rows A e) i (.var .z))))
    (inj (sum.rows A e) i (.var .z)) (v := v)
  simp only [Val.subst₁, Val.substTop, flattenSum_subst, nestSum_subst, inj_subst, Val.subst,
    Subst.cons] at h
  exact h fun j _ _ => (nestSum_congr U A e (flattenSum_inj U A e i j _)).trans (nestSum_inj U A e i j _)

theorem nest_flattenSum (v : Val S Γ (sum.fold (sum.rows A e))) :
    VEq U (nestSum A e (flattenSum A e v)) v := by
  have h := sum_ext U (sum.rows A e) (nestSum A e (flattenSum A e (.var .z))) (.var .z) (v := v)
  simp only [Val.subst₁, Val.substTop, flattenSum_subst, nestSum_subst, inj_subst, Val.subst, Subst.cons] at h
  exact h fun i _ _ => nest_flattenSum_row U A e i _

end Values

section Computations

variable {C : SSA.EEC.CTy S.Base} (A : Fin n → SSA.EEC.CTy S.Base) (e : (Σ i, Fin (w i)) ≃ Fin n)

private theorem matchArms_congr : ∀ {l} (B : Fin l → SSA.EEC.CTy S.Base)
    (k r : ∀ i, Cmp S Γ (some (B i)) C), (∀ i, CEq U (k i) (r i)) →
    CEq U (oplus.pack (P := fun a => Cmp S Γ (some a) C) (.absurd .stoup)
      (fun x y => .match_ .stoup x y) B k)
      (oplus.pack (P := fun a => Cmp S Γ (some a) C) (.absurd .stoup)
      (fun x y => .match_ .stoup x y) B r)
  | 0, _, _, _, _ => .refl _
  | 1, _, _, _, h => h 0
  | _ + 2, B, k, r, h => .match_congr (.refl _) (h 0)
      (matchArms_congr (fun i => B i.succ) (fun i => k i.succ) (fun i => r i.succ) (fun i => h i.succ))

theorem matchSum_congr {t t' : Cmp S Γ Δ (oplus.fold A)} (h : CEq U t t')
    {k r : ∀ i, Cmp S Γ (some (A i)) C} (hr : ∀ i, CEq U (k i) (r i)) :
    CEq U (matchSum A t k) (matchSum A t' r) := by
  rcases n with _ | _ | n
  · exact .absurd_congr h
  · exact .slet_congr h (hr 0)
  · exact .match_congr h (hr 0)
      (matchArms_congr U (fun i => A i.succ) (fun i => k i.succ) (fun i => r i.succ) (fun i => hr i.succ))

theorem choice_ext (k r : Cmp S Γ (some (oplus.fold A)) C)
    (h : ∀ i, CEq U (k.ssubst (inject A i .stoup)) (r.ssubst (inject A i .stoup)))
    (t : Cmp S Γ Δ (oplus.fold A)) : CEq U (k.ssubst t) (r.ssubst t) :=
  (matchSum_eta U A t k).symm.trans ((matchSum_congr U A (.refl t) h).trans (matchSum_eta U A t r))

private theorem nestMatchArm_at (i : Fin m) (j : Fin (w i)) :
    nestMatchArm (Ξ := Γ) A e (e ⟨i, j⟩) =
      inject (oplus.rows A e) i (inject (fun k => A (e ⟨i, k⟩)) j .stoup) :=
  Equiv.piCongrLeft_apply_apply _ e _ ⟨i, j⟩

theorem nestChoice_inject (i : Fin m) (j : Fin (w i)) (t : Cmp S Γ Δ (A (e ⟨i, j⟩))) :
    CEq U (nestChoice A e (inject A (e ⟨i, j⟩) t))
      (inject (oplus.rows A e) i (inject (fun k => A (e ⟨i, k⟩)) j t)) := by
  have h := matchSum_inject U A (e ⟨i, j⟩) t (nestMatchArm A e)
  simpa only [nestChoice, nestMatchArm_at, inject_ssubst, Cmp.stoup_ssubst] using h

theorem flattenChoice_inject (i : Fin m) (j : Fin (w i)) (t : Cmp S Γ Δ (A (e ⟨i, j⟩))) :
    CEq U (flattenChoice A e (inject (oplus.rows A e) i (inject (fun k => A (e ⟨i, k⟩)) j t)))
      (inject A (e ⟨i, j⟩) t) := by
  unfold flattenChoice
  refine (matchSum_inject U _ i _ _).trans ?_
  simp only [matchSum_ssubst, Cmp.stoup_ssubst]
  refine (matchSum_inject U _ j _ _).trans ?_
  simp only [inject_ssubst, Cmp.stoup_ssubst]
  exact .refl _

theorem nestChoice_ssubst (v : Cmp S Γ (some C) (oplus.fold A)) (t : Cmp S Γ Δ C) :
    (nestChoice A e v).ssubst t = nestChoice A e (v.ssubst t) :=
  matchSum_ssubst t A v _

theorem flattenChoice_ssubst (v : Cmp S Γ (some C) (oplus.fold (oplus.rows A e))) (t : Cmp S Γ Δ C) :
    (flattenChoice A e v).ssubst t = flattenChoice A e (v.ssubst t) :=
  matchSum_ssubst t (oplus.rows A e) v _

theorem nestChoice_congr {t t' : Cmp S Γ Δ (oplus.fold A)} (h : CEq U t t') :
    CEq U (nestChoice A e t) (nestChoice A e t') :=
  matchSum_congr U A h (fun _ => .refl _)

theorem flattenChoice_congr {t t' : Cmp S Γ Δ (oplus.fold (oplus.rows A e))} (h : CEq U t t') :
    CEq U (flattenChoice A e t) (flattenChoice A e t') :=
  matchSum_congr U (oplus.rows A e) h (fun _ => .refl _)

theorem flatten_nestChoice (t : Cmp S Γ Δ (oplus.fold A)) :
    CEq U (flattenChoice A e (nestChoice A e t)) t := by
  have h := choice_ext U A (flattenChoice A e (nestChoice A e .stoup)) .stoup (t := t)
  simp only [flattenChoice_ssubst, nestChoice_ssubst, Cmp.stoup_ssubst] at h
  apply h
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
  exact (flattenChoice_congr U A e (nestChoice_inject U A e i j _)).trans (flattenChoice_inject U A e i j _)

private theorem nest_flattenChoice_row (i : Fin m) (t : Cmp S Γ Δ (oplus.rows A e i)) :
    CEq U (nestChoice A e (flattenChoice A e (inject (oplus.rows A e) i t))) (inject (oplus.rows A e) i t) := by
  have h := choice_ext U (fun k => A (e ⟨i, k⟩))
    (nestChoice A e (flattenChoice A e (inject (oplus.rows A e) i .stoup)))
    (inject (oplus.rows A e) i .stoup) (t := t)
  simp only [flattenChoice_ssubst, nestChoice_ssubst, inject_ssubst, Cmp.stoup_ssubst] at h
  exact h fun j => (nestChoice_congr U A e (flattenChoice_inject U A e i j _)).trans
    (nestChoice_inject U A e i j _)

theorem nest_flattenChoice (t : Cmp S Γ Δ (oplus.fold (oplus.rows A e))) :
    CEq U (nestChoice A e (flattenChoice A e t)) t := by
  have h := choice_ext U (oplus.rows A e) (nestChoice A e (flattenChoice A e .stoup)) .stoup (t := t)
  simp only [flattenChoice_ssubst, nestChoice_ssubst, Cmp.stoup_ssubst] at h
  exact h fun i => nest_flattenChoice_row U A e i _

end Computations
end Silmaril.Proofs.SSA.IndexedKrishnaswami.RowSums
