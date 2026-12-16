module

public import Silmaril.SSA.AssertionPowerset.Structural.Thms

public section

namespace Silmaril.SSA.AssertionPowerset.Spec.Proofs

open _root_.SSA SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ : Ctx S} {L E M N : S.LTy} {P : S.CTy} {t s : LTm S Γ L P} {ext fr : Bool}

private theorem lift_plain (h : Plain t s) (γ : C.Env Γ) (x : C.Arg P) (Q : Post H (C.Exit L)) :
    C.EqDer G ext fr ⟨t, γ, x⟩ ⟨s, γ, x⟩ (C.need t γ x Q) Q :=
  .step (.plain h) (need_der t γ x Q)

private theorem back_need (h : Lbl S Γ N M) (γ : C.Env Γ)
    (K : Post H (C.Exit E)) (J : Post H (C.Exit N)) :
    (fun y => C.need (back (K := E) h) γ y (Sum.elim K J)) =
      Sum.elim K (fun x => C.need h γ x J) := by
  funext y
  cases y with
  | inl _ => rfl
  | inr a =>
    change C.need (h.ssubst (.snd .stoup)) γ a _ = _
    rw [need, eval_ssubst]
    rfl

private theorem lift_uniform (s : Lbl S Γ L E) (h : Lbl S Γ N M)
    (t : Lbl S Γ (.prod E M) M) (d : Lbl S Γ (.prod E N) N) (pure : h.Pure)
    (sq : LEqv (t.ssubst (back h)) (h.ssubst d)) (γ : C.Env Γ) (x : C.Exit M)
    (Q : Post H (C.Exit L))
    (ih : ∀ a R, C.EqDer G ext fr ⟨t.ssubst (back h), γ, a⟩ ⟨h.ssubst d, γ, a⟩
      (C.need (t.ssubst (back h)) γ a R) R) :
    C.EqDer G ext fr ⟨.fix s t, γ, x⟩ ⟨h.ssubst (.fix s d), γ, x⟩ (C.need (.fix s t) γ x Q) Q := by
  let K := fun a => C.need s γ a Q
  let J := fun a => Req.loop (C.need d γ) a K
  let I := fun a => C.need h γ a J
  have advance (a : C.Exit M) : C.need (t.ssubst (back h)) γ a (Sum.elim K J) = I a := by
    rw [need, eval_eq sq, eval_ssubst]
    change C.need h γ a (fun y => C.need d γ y (Sum.elim K J)) = I a
    apply congrArg (C.need h γ a)
    exact funext fun y => (Req.loop_fix (C.need d γ) K y).symm
  have start : C.need (.fix s t) γ x Q = I x := by
    rw [need, eval_eq (LEqv.fix_unif s h t d pure sq), eval_ssubst]
    rfl
  rw [start]
  refine .sim K I J (fun y => need_der s γ y Q) ?_ ?_ (fun y => need_der h γ y J) ?_
  · intro a
    apply der_iff.mpr
    rw [← advance, need, eval_ssubst]
    change C.need t γ a (fun y => C.need (back h) γ y (Sum.elim K J)) ⊆ _
    rw [back_need]
  · exact fun a => der_iff.mpr (Req.loop_fix (C.need d γ) K a).le
  · exact fun a => .conseq (ih a _) (advance a).ge le_rfl

theorem lift_lab (h : LEqv t s) (γ : C.Env Γ) (x : C.Arg P) (Q : Post H (C.Exit L)) :
    C.EqDer G ext fr ⟨t, γ, x⟩ ⟨s, γ, x⟩ (C.need t γ x Q) Q := by
  induction h with
  | refl t => exact .refl (need_der t γ x Q)
  | symm h i =>
    rw [need, ← eval_eq h]
    exact .symm (i γ x Q)
  | trans h _ i j =>
    refine .trans (i γ x Q) ?_
    rw [need, eval_eq h]
    exact j γ x Q
  | fst_congr _ ih => exact lift_steps (.fst _) (.fst _) (ih γ (.inl x) Q)
  | snd_congr _ ih => exact lift_steps (.snd _) (.snd _) (ih γ (.inr x) Q)
  | pair_congr _ _ i j =>
    cases x with
    | inl a => exact lift_steps (.left _ _) (.left _ _) (i γ a Q)
    | inr a => exact lift_steps (.right _ _) (.right _ _) (j γ a Q)
  | lam_congr _ i => exact lift_steps (.lam _) (.lam _) (i (γ, x) .unit Q)
  | @app_congr Γ L A t t' v v' _ e i =>
    refine lift_steps (.app t v) (.app t' v') ?_
    rw [← C.interp.sound_val e]
    exact i γ (C.interp.interpP v γ) Q
  | @let_congr Γ L A v v' r r' e _ i =>
    refine lift_steps (.let_ v r) (.let_ v' r') ?_
    rw [← C.interp.sound_val e]
    exact i (γ, C.interp.interpP v γ) .unit Q
  | @letpair_congr Γ L A B v v' r r' e _ i =>
    refine lift_steps (.letpair v r) (.letpair v' r') ?_
    rw [← C.interp.sound_val e]
    exact i ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) .unit Q
  | @case_congr Γ L A B v v' t t' s s' e _ _ i j =>
    have eq : C.interp.interpP v' γ = C.interp.interpP v γ := by rw [C.interp.sound_val e]
    cases x
    rw [need, eval_case]
    cases test : C.interp.interpP v γ with
    | inl a => exact lift_steps (.caseL v t s test) (.caseL v' t' s' (eq.trans test)) (i (γ, a) .unit Q)
    | inr a => exact lift_steps (.caseR v t s test) (.caseR v' t' s' (eq.trans test)) (j (γ, a) .unit Q)
  | @abort_congr Γ L v => exact (C.interp.interpP v γ).elim
  | @op_congr Γ L f v v' r r' e _ i =>
    apply EqDer.cover
    rintro a ⟨g, F, ha, hk⟩
    refine .conseq (.op g F (by rw [C.interp.sound_val e]) ?_) (Set.singleton_subset_iff.mpr ha) le_rfl
    exact fun z => .conseq (i (γ, z) .unit Q) (hk z) le_rfl
  | @slet_congr Γ L M P s s' t t' _ _ i j =>
    rw [need, eval_slet]
    exact .slet (fun a => C.need s γ a Q) (j γ x _) (fun a => i γ a Q)
  | @fix_congr Γ L M N s s' t t' _ _ i j =>
    let K := fun a => C.need s γ a Q
    let I := fun a => Req.loop (C.need t γ) a K
    exact .fix K I (fun a => i γ a Q)
      (fun a => .conseq (j γ a (Sum.elim K I)) (Req.loop_fix (C.need t γ) K a).le le_rfl)
  | fix_unif s h t d pure sq i => exact lift_uniform s h t d pure sq γ x Q (i γ)
  | arr_beta => exact lift_plain (.arr_beta ..) γ x Q
  | arr_eta => exact lift_plain (.arr_eta ..) γ x Q
  | fst_pair => exact lift_plain (.fst_pair ..) γ x Q
  | snd_pair => exact lift_plain (.snd_pair ..) γ x Q
  | pair_eta => exact lift_plain (.pair_eta ..) γ x Q
  | top_eta => exact lift_plain (.top_eta ..) γ x Q
  | letpair_beta => exact lift_plain (.letpair_beta ..) γ x Q
  | letpair_eta => exact lift_plain (.letpair_eta ..) γ x Q
  | case_beta_l => exact lift_plain (.case_beta_l ..) γ x Q
  | case_beta_r => exact lift_plain (.case_beta_r ..) γ x Q
  | case_eta => exact lift_plain (.case_eta ..) γ x Q
  | zero_eta => exact lift_plain (.zero_eta ..) γ x Q
  | let_beta => exact lift_plain (.let_beta ..) γ x Q
  | slet_beta => exact lift_plain (.slet_beta ..) γ x Q
  | fix_beta => exact lift_plain (.fix_beta ..) γ x Q
  | fix_nat => exact lift_plain (.fix_nat ..) γ x Q
  | fix_diag => exact lift_plain (.fix_diag ..) γ x Q

theorem proves_lab (e : LEqv t s) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Proves G ext t s W R :=
  fun γ x => .conseq (lift_lab e γ x (R γ)) (der_need (d γ x)) le_rfl

theorem proves_rewrite {A : S.Ty} (r : LTm S (A :: Γ) L P) (v w : Tm S .pure Γ A)
    {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (same : ∀ γ x a, a ∈ W γ x → C.interp.interpP v γ = C.interp.interpP w γ)
    (typed : C.Typed (r.subst₁ v) W R) : C.Proves G ext (r.subst₁ v) (r.subst₁ w) W R := by
  intro γ x
  apply EqDer.cover
  intro a ha
  have e : C.interp.subst ((Subst.id Γ).cons v) γ = C.interp.subst ((Subst.id Γ).cons w) γ := by
    rw [C.interp.subst_cons, C.interp.subst_cons]
    exact Prod.ext rfl (same γ x a ha)
  have d : C.Der false (r.subst₁ v) γ x {a} (R γ) :=
    .conseq (remove_frame (typed γ x)) (Set.singleton_subset_iff.mpr ha) le_rfl
  refine lift_steps (.subst _ r) (.subst _ r) ?_
  rw [← e]
  exact .refl ((step_der (.subst ((Subst.id Γ).cons v) r) _ _).mp d)

end Silmaril.SSA.AssertionPowerset.Spec.Proofs
