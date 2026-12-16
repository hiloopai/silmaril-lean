module

public import Silmaril.SSA.PowersetNormal.Thms

/-! # Lifting λ_lab equations to a single finite proof -/

public section

namespace Silmaril.SSA.PowersetNormal.Proofs

open _root_.SSA AssertionPowerset PowersetC1.Finite

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L E M N : S.LTy} {P : S.CTy} {I : Type}
    {t s : LTm S Γ L P} {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C}

private theorem plain (G : Ghosts C) (e : Spec.Plain t s) (d : Normal C t U Q) :
    Proof C Ax t s U Q :=
  .plain e d.typing ((normal_eq G (Spec.plain_lab e)).mp d).typing

private theorem need_back (h : Lbl S Γ N M)
    (K : Pred C I Γ (.lab E)) (J : Pred C I Γ (.lab N)) :
    need C (Spec.back h) (combine K J) = combine K (need C h J) := by
  funext i γ y
  cases y with
  | inl _ => rfl
  | inr a =>
    change C.need (h.ssubst (.snd .stoup)) γ a _ = _
    rw [Spec.need, Spec.eval_ssubst]
    rfl

/-- Use the greatest target invariant and transport it back along h.
This makes the square typable at one pair of invariants for all inputs. -/
private theorem uniform (G : Ghosts C) (s : Lbl S Γ L E) (h : Lbl S Γ N M)
    (t : Lbl S Γ (.prod E M) M) (d : Lbl S Γ (.prod E N) N) (pure : h.Pure)
    (sq : LEqv (t.ssubst (Spec.back h)) (h.ssubst d))
    (ih : ∀ {V : Pred C I Γ (.lab M)} {R : Pred C I Γ (.lab (.prod E N))},
      Normal C (t.ssubst (Spec.back h)) V R → Proof C Ax (t.ssubst (Spec.back h)) (h.ssubst d) V R)
    {W : Pred C I Γ (.lab M)} (hw : Normal C (.fix s t) W Q) :
    Proof C Ax (.fix s t) (h.ssubst (.fix s d)) W Q := by
  let K := need C s Q
  let J := need C (.fix s d) Q
  let V := need C h J
  have loop : need C d (combine K J) = J :=
    funext fun i => funext fun γ => funext fun y => (Req.loop_fix (C.need d γ) (K i γ) y).symm
  have advance : need C (t.ssubst (Spec.back h)) (combine K J) = V := by
    funext i γ a
    rw [need, Spec.need, Spec.eval_eq sq, Spec.eval_ssubst]
    change C.need h γ a (need C d (combine K J) i γ) = V i γ a
    rw [loop]
    rfl
  have self : need C t (combine K V) = V := by
    change need C t (combine K (need C h J)) = _
    rw [← need_back, ← advance]
    funext i γ a
    simp only [need, Spec.need, Spec.eval_ssubst]
    rfl
  have start : need C (h.ssubst (.fix s d)) Q = V := by
    funext i γ a
    rw [need, Spec.need, Spec.eval_ssubst]
    rfl
  have sub : W ≤ V := start ▸ (normal_iff_need G).mp
    ((normal_eq G (LEqv.fix_unif s h t d pure sq)).mp hw)
  exact .conseq (.unif pure ((normal_iff_need G).mpr le_rfl).typing
    ((normal_iff_need G).mpr self.ge).typing ((normal_iff_need G).mpr loop.ge).typing
    ((normal_iff_need G).mpr le_rfl).typing (ih ((normal_iff_need G).mpr advance.ge))
    ((normal_iff_need G).mpr start.ge).typing) sub le_rfl

theorem lift (G : Ghosts C) (e : LEqv t s) (d : Normal C t U Q) : Proof C Ax t s U Q := by
  induction e generalizing I with
  | refl => exact .refl d.typing
  | symm e ih => exact .symm (ih ((normal_eq G e).mpr d))
  | trans e _ i j => exact .trans (i d) (j ((normal_eq G e).mp d))
  | fst_congr _ i =>
    cases d with | fst a sub => exact .conseq (.fst (i a)) sub le_rfl
  | snd_congr _ i =>
    cases d with | snd a sub => exact .conseq (.snd (i a)) sub le_rfl
  | pair_congr _ _ i j =>
    cases d with | pair a b sub => exact .conseq (.pair (i a) (j b)) sub le_rfl
  | lam_congr _ i =>
    cases d with | lam a sub => exact .conseq (.lam (i a)) sub le_rfl
  | app_congr _ v i =>
    cases d with | app _ a sub => exact .conseq (.app (C.interp.sound_val v) (i a)) sub le_rfl
  | let_congr v _ i =>
    cases d with | let_ _ a => exact .let_ (C.interp.sound_val v) (i a)
  | letpair_congr v _ i =>
    cases d with | letpair _ a => exact .letpair (C.interp.sound_val v) (i a)
  | case_congr v _ _ i j =>
    cases d with | case _ a b => exact .case (C.interp.sound_val v) (i a) (j b)
  | @abort_congr Γ L v w _ => exact .zero v (.abort v) (.abort w)
  | op_congr _ v _ i =>
    cases d with
    | op a k sub => exact .conseq (.existsGhost (.op a (C.interp.sound_val v) (i k))) sub le_rfl
  | slet_congr _ _ i j =>
    cases d with | slet a b => exact .slet (i a) (j b)
  | fix_congr _ _ i j =>
    cases d with | fix a b sub => exact .conseq (.fix (i a) (j b)) sub le_rfl
  | fix_unif s h t d' pure sq i => exact uniform G s h t d' pure sq i d
  | arr_beta => exact plain G (.arr_beta ..) d
  | arr_eta => exact plain G (.arr_eta ..) d
  | fst_pair => exact plain G (.fst_pair ..) d
  | snd_pair => exact plain G (.snd_pair ..) d
  | pair_eta => exact plain G (.pair_eta ..) d
  | top_eta => exact plain G (.top_eta ..) d
  | letpair_beta => exact plain G (.letpair_beta ..) d
  | letpair_eta => exact plain G (.letpair_eta ..) d
  | case_beta_l => exact plain G (.case_beta_l ..) d
  | case_beta_r => exact plain G (.case_beta_r ..) d
  | case_eta => exact plain G (.case_eta ..) d
  | zero_eta => exact plain G (.zero_eta ..) d
  | let_beta => exact plain G (.let_beta ..) d
  | slet_beta => exact plain G (.slet_beta ..) d
  | fix_beta => exact plain G (.fix_beta ..) d
  | fix_nat => exact plain G (.fix_nat ..) d
  | fix_diag => exact plain G (.fix_diag ..) d

end Silmaril.SSA.PowersetNormal.Proofs
