module

public import Silmaril.SSA.PowersetC1.Rules

/-! Specialization of a single derivation, including value binders,
ghost elimination, the loop invariant and the simulation square. -/

public section

namespace Silmaril.SSA.PowersetC1.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetC1.Finite

universe u
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
  {I : Type u} {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {t s : LTm S Γ L P}
  {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}

private theorem dropStep {A : S.Ty} (γ : C.Env Γ) (y : C.impl.ty A) (x : C.Arg P) :
    Spec.Step (C := C) ⟨t.wk (B := A), (γ, y), x⟩ ⟨t, γ, x⟩ := by
  have h := Spec.Step.ren (C := C) (γ := (γ, y)) (x := x) (Ren.wk (A := A)) t
  rw [Interp.ren_wk] at h
  exact h

theorem specialize_typing (h : Typing C t U Q) : ∀ i, C.Typed t (U i) (Q i) := by
  intro i γ x
  induction h with
  | stoup => exact .stoup
  | top => exact x.elim
  | fst _ ih => exact .fst (ih i γ (.inl x))
  | snd _ ih => exact .snd (ih i γ (.inr x))
  | pair _ _ ht hs =>
    cases x with
    | inl y => exact .left (ht i γ y)
    | inr y => exact .right (hs i γ y)
  | lam _ ih => exact .lam (ih i (γ, x) .unit)
  | app v _ ih => exact .app (ih i γ (C.interp.interpP v γ))
  | let_ v _ ih =>
    exact .let_ (.conseq (ih i (γ, C.interp.interpP v γ) .unit) (fun _ h => ⟨h, rfl⟩) le_rfl)
  | letpair v _ ih =>
    let y := C.interp.interpP v γ
    exact .letpair (.conseq (ih i ((γ, y.1), y.2) .unit) (fun _ h => ⟨h, rfl⟩) le_rfl)
  | case v _ _ ht hs =>
    cases e : C.interp.interpP v γ with
    | inl y => exact .caseL e (.conseq (ht i (γ, y) .unit) (fun _ h => ⟨h, e⟩) le_rfl)
    | inr y => exact .caseR e (.conseq (hs i (γ, y) .unit) (fun _ h => ⟨h, e⟩) le_rfl)
  | abort v => exact (C.interp.interpP v γ).elim
  | op a _ ih => exact .op (a.ghost i γ) (a.frame i γ) (fun y => ih i (γ, y) .unit)
  | slet _ _ hs ht => exact .slet _ (ht i γ x) (hs i γ)
  | fix _ _ hs ht => exact .fix _ _ (hs i γ) (ht i γ)
  | conseq _ a b ih => exact .conseq (ih i γ x) (a i γ x) (b i γ)
  | union _ _ ht hs =>
    apply Spec.der_iff.mpr
    exact Set.union_subset (Spec.der_need (ht i γ x)) (Spec.der_need (hs i γ x))
  | existsGhost _ ih =>
    exact Spec.der_iff.mpr (Set.iUnion_subset fun y => Spec.der_need (ih (i, y) γ x))
  | existsData _ ih =>
    apply Spec.der_iff.mpr
    refine Set.iUnion_subset fun y => ?_
    exact Spec.der_need ((Spec.step_der (dropStep γ y x) _ _).mp
      (Spec.remove_frame (ih i (γ, y) x)))
  | empty => exact .cover fun _ k => k.elim
  | frame F _ ih => exact .frame (F i γ) rfl (ih i γ x)

variable {Ax : Leaves.{u} C} {G : C.Schemas}

theorem specialize_proof
    (ok : ∀ {I Γ L} (a b : Reg S Γ L) (W : Pred C I Γ .reg) R,
      Ax a b W R → fromSchemas C G a b W R)
    (h : Proof C Ax t s U Q) : ∀ i, C.Proves G false t s (U i) (Q i) := by
  intro i γ x
  induction h with
  | refl d => exact .refl (Spec.remove_frame (specialize_typing d i γ x))
  | symm _ ih => exact .symm (ih i γ x)
  | trans _ _ hf hg => exact .trans (hf i γ x) (hg i γ x)
  | conseq _ a b ih => exact .conseq (ih i γ x) (a i γ x) (b i γ)
  | union _ _ ht hs =>
    refine .cover fun y hy => ?_
    cases hy with
    | inl h => exact .conseq (ht i γ x) (Set.singleton_subset_iff.mpr h) le_rfl
    | inr h => exact .conseq (hs i γ x) (Set.singleton_subset_iff.mpr h) le_rfl
  | existsGhost _ ih => exact (Spec.eq_union _).mpr (fun y => ih (i, y) γ x)
  | existsData _ ih =>
    refine (Spec.eq_union _).mpr fun y => ?_
    have e := ih i (γ, y) x
    obtain ⟨a, b⟩ := Spec.eqder_typed e
    exact .trans (.symm (.step (dropStep γ y x) a)) (.trans e (.step (dropStep γ y x) b))
  | empty => exact .cover fun _ k => k.elim
  | frame F _ ih => exact .frame (F i γ) rfl (ih i γ x)
  | fst _ ih => exact Spec.lift_steps (.fst _) (.fst _) (ih i γ (.inl x))
  | snd _ ih => exact Spec.lift_steps (.snd _) (.snd _) (ih i γ (.inr x))
  | pair _ _ ht hs =>
    cases x with
    | inl y => exact Spec.lift_steps (.left ..) (.left ..) (ht i γ y)
    | inr y => exact Spec.lift_steps (.right ..) (.right ..) (hs i γ y)
  | lam _ ih => exact Spec.lift_steps (.lam _) (.lam _) (ih i (γ, x) .unit)
  | app e _ ih =>
    apply Spec.lift_steps (.app ..) (.app ..)
    rw [← e]
    exact ih i γ _
  | let_ e _ ih =>
    apply Spec.lift_steps (.let_ ..) (.let_ ..)
    rw [← e]
    exact .conseq (ih i _ .unit) (fun _ h => ⟨h, rfl⟩) le_rfl
  | letpair e _ ih =>
    apply Spec.lift_steps (.letpair ..) (.letpair ..)
    rw [← e]
    exact .conseq (ih i _ .unit) (fun _ h => ⟨h, rfl⟩) le_rfl
  | @case _ _ _ _ _ _ _ v w _ _ _ _ e _ _ ht hs =>
    cases s : C.interp.interpP v γ with
    | inl y =>
      apply Spec.lift_steps (.caseL _ _ _ s) (.caseL _ _ _ (e ▸ s))
      exact .conseq (ht i (γ, y) .unit) (fun _ h => ⟨h, s⟩) le_rfl
    | inr y =>
      apply Spec.lift_steps (.caseR _ _ _ s) (.caseR _ _ _ (e ▸ s))
      exact .conseq (hs i (γ, y) .unit) (fun _ h => ⟨h, s⟩) le_rfl
  | op a e _ ih =>
    exact .op (a.ghost i γ) (a.frame i γ) (by rw [e]) (fun y => ih i (γ, y) .unit)
  | slet _ _ hs ht => exact .slet _ (ht i γ x) (hs i γ)
  | fix _ _ hs ht => exact .fix _ _ (hs i γ) (ht i γ)
  | plain p d _ => exact .step (.plain p) (Spec.remove_frame (specialize_typing d i γ x))
  | zero v => exact (C.interp.interpP v γ).elim
  | rewrite r v w p d _ =>
    exact Spec.proves_rewrite r v w (fun δ _ => p i δ) (specialize_typing d i) γ x
  | unif _ s t d h _ _ ih =>
    exact .sim _ _ _ (fun y => Spec.remove_frame (specialize_typing s i γ y))
      (fun y => Spec.remove_frame (specialize_typing t i γ y))
      (fun y => Spec.remove_frame (specialize_typing d i γ y))
      (fun y => Spec.remove_frame (specialize_typing h i γ y)) (ih i γ)
  | given a dt ds =>
    obtain ⟨F, e, incl⟩ := ok _ _ _ _ a i γ
    exact .schema e incl (Spec.remove_frame (specialize_typing dt i γ x))
      (Spec.remove_frame (specialize_typing ds i γ x))

private theorem witness_eq {f : S.EOp} {v w : Tm S .pure Γ (S.esrc f)}
    (a : Witness C I f v) (eq : C.interp.interpP v = C.interp.interpP w) :
    ∃ b : Witness C I f w, a.pre = b.pre ∧ a.post = b.post := by
  have aux (p q : C.Env Γ → C.impl.ty (S.esrc f)) (h : p = q)
      (e : ∀ (_ : I) γ, (C.contract f (p γ)).Ghost) :
      ∃ e' : ∀ (_ : I) γ, (C.contract f (q γ)).Ghost,
        (∀ i γ, (C.contract f _).pre (e i γ) = (C.contract f _).pre (e' i γ)) ∧
        (∀ i γ, (C.contract f _).post (e i γ) = (C.contract f _).post (e' i γ)) := by
    subst q
    exact ⟨e, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨e', p, q⟩ := aux _ _ (by rw [eq]) a.ghost
  refine ⟨⟨e', a.frame⟩, ?_, ?_⟩
  · funext i γ _
    exact congrArg (fun s => star s (a.frame i γ)) (p i γ)
  · funext i δ _
    exact congrArg (fun s => star (s δ.2) (a.frame i δ.1)) (q i δ.1)

theorem endpoints (h : Proof C Ax t s U Q) : Typing C t U Q ∧ Typing C s U Q := by
  induction h with
  | refl d => exact ⟨d, d⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ a b => exact ⟨a.1, b.2⟩
  | conseq _ a b ih => exact ⟨.conseq ih.1 a b, .conseq ih.2 a b⟩
  | union _ _ a b => exact ⟨.union a.1 b.1, .union a.2 b.2⟩
  | existsGhost _ ih => exact ⟨.existsGhost ih.1, .existsGhost ih.2⟩
  | existsData _ ih => exact ⟨.existsData ih.1, .existsData ih.2⟩
  | empty => exact ⟨.empty .., .empty ..⟩
  | frame F _ ih => exact ⟨.frame F ih.1, .frame F ih.2⟩
  | fst _ ih => exact ⟨.fst ih.1, .fst ih.2⟩
  | snd _ ih => exact ⟨.snd ih.1, .snd ih.2⟩
  | pair _ _ a b => exact ⟨.pair a.1 b.1, .pair a.2 b.2⟩
  | lam _ ih => exact ⟨.lam ih.1, .lam ih.2⟩
  | app e _ ih =>
    refine ⟨.app _ ih.1, ?_⟩
    rw [e]
    exact .app _ ih.2
  | let_ e _ ih =>
    refine ⟨.let_ _ ih.1, .let_ _ ?_⟩
    rw [← e]
    exact ih.2
  | letpair e _ ih =>
    refine ⟨.letpair _ ih.1, .letpair _ ?_⟩
    unfold splitPair
    rw [← e]
    exact ih.2
  | case e _ _ a b =>
    refine ⟨.case _ a.1 b.1, .case _ ?_ ?_⟩ <;> rw [← e]
    · exact a.2
    · exact b.2
  | op a eq _ ih =>
    obtain ⟨b, p, q⟩ := witness_eq a eq
    exact ⟨.op a ih.1, p.symm ▸ .op b (q ▸ ih.2)⟩
  | slet _ _ a b => exact ⟨.slet a.1 b.1, .slet a.2 b.2⟩
  | fix _ _ a b => exact ⟨.fix a.1 b.1, .fix a.2 b.2⟩
  | plain _ a b | zero _ a b | rewrite _ _ _ _ a b | given _ a b => exact ⟨a, b⟩
  | unif _ s t _ _ _ d _ => exact ⟨.fix s t, d⟩

end Silmaril.SSA.PowersetC1.Proofs
