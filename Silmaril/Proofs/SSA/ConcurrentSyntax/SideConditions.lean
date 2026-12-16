module

public import Silmaril.SSA.ConcurrentSyntax.Defs

/-!
# S7. Global side conditions and local lock precision

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

private theorem surj_lift {A : S.Ty} {ρ : Ren Γ Δ} (h : Function.Surjective (I.renEnv ρ)) :
    Function.Surjective (I.renEnv (ρ.lift (A := A))) := by
  rintro ⟨γ, a⟩
  obtain ⟨δ, rfl⟩ := h γ
  exact ⟨(δ, a), I.renEnv_lift ρ δ a⟩

private theorem unrename (t : CTm T Γ l P) (ρ : Ren Γ Δ)
    (h : Function.Surjective (I.renEnv ρ)) (δ : I.env Δ) (hc : checks (t.ren ρ) δ) :
    checks t (I.renEnv ρ δ) := by
  induction t generalizing Δ <;> try exact trivial
  all_goals simp only [checks, CTm.ren, I.val_ren] at hc ⊢
  case let_ ih =>
    simpa only [I.renEnv_lift] using ih ρ.lift (surj_lift h) _ hc
  case letpair ih =>
    simpa only [I.renEnv_lift] using ih ρ.lift.lift (surj_lift (surj_lift h)) _ hc
  case case v r s hr hs =>
    cases e : I.val v (I.renEnv ρ δ) <;> rw [e] at hc
    · simpa only [I.renEnv_lift, Sum.elim_inl] using hr ρ.lift (surj_lift h) _ hc
    · simpa only [I.renEnv_lift, Sum.elim_inr] using hs ρ.lift (surj_lift h) _ hc
  all_goals
    intro γ
    obtain ⟨θ, rfl⟩ := h γ
    first | exact hc θ | rw [← RTm.fam_ren]; exact hc θ

private def JudgChecks : CJudg T 𝓔 → Prop
  | .reg _ _ r Q _ => ∀ γ, (Q.sat γ).Nonempty → checks r γ
  | _ => True

set_option maxHeartbeats 800000 in
private theorem checks_aux {j : CJudg T 𝓔} (d : CDer Sg 𝓔 Ax j) : JudgChecks j := by
  induction d <;> try exact trivial
  all_goals try assumption
  all_goals intro γ ⟨w, hw⟩
  all_goals try exact trivial
  all_goals try assumption
  case bot => exact hw.elim
  case conseq hp ih => exact ih γ ⟨w, hp γ hw⟩
  case or h g => exact hw.elim (fun p => h γ ⟨w, p⟩) (fun p => g γ ⟨w, p⟩)
  case frameReg ih =>
    obtain ⟨a, _, ha, _⟩ := hw
    exact ih γ ⟨a, ha⟩
  case roInv ih =>
    obtain ⟨a, _, ha, _⟩ := hw
    exact ih γ ⟨a, ha.1⟩
  case exReg r _ _ ih =>
    obtain ⟨a, ha⟩ := hw
    have h := unrename r Ren.wk (fun θ => ⟨(θ, a), I.renEnv_wk θ a⟩) (γ, a) (ih _ ⟨w, ha⟩)
    rwa [I.renEnv_wk] at h
  case let_ v _ _ _ ih =>
    simp only [checks, ← T.val_eq]
    exact ih _ ⟨w, hw, rfl⟩
  case letpair v _ _ _ ih =>
    simp only [checks, ← T.val_eq]
    exact ih _ ⟨w, hw, rfl⟩
  case case v _ _ _ _ _ _ h g =>
    simp only [checks, ← T.val_eq]
    cases e : T.parts.val v γ with
    | inl a => exact h (γ, a) ⟨w, hw, e⟩
    | inr a => exact g (γ, a) ⟨w, hw, e⟩

theorem check_typing {μ : Mode} {r : CTm T Γ l .reg} {Q : CAssn T Γ} {ε : 𝓔.E Γ}
    (d : CDer Sg 𝓔 Ax (.reg μ L r Q ε)) (γ : I.env Γ) (hq : (Q.sat γ).Nonempty) :
    checks r γ := checks_aux d γ hq

/-- Including precision in held ownership selects exactly one part of the
    current resource to return to the lock. No other lock needs to be precise. -/
theorem release_unique {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {m : WithTop ℕ} {O : Finset ℕ}
    {v : Tm S .pure Γ (.base T.lck)} {R : FmlIn T Γ} {F : CAssn T Γ}
    {γ : I.env Γ} {z : LPart 𝔸 W T.Fml}
    (h : z ∈ ((((Ref.obsA T Γ m O).star R.assn).star
      ((heldA q hq hq' v R).and (precision R))).star F).sat γ) :
    ∃! p, p ∈ T.sem (R.at γ) ∧ Sub p z.1 := by
  obtain ⟨_, _, ⟨_, _, ⟨_, r, _, hr, j⟩, ⟨_, hp⟩, j'⟩, _, j''⟩ := h
  have hi : Sub r.1 z.1 := Sub.trans (Sub.trans ⟨_, j.1⟩ ⟨_, join_comm j'.1⟩) ⟨_, join_comm j''.1⟩
  exact ⟨r.1, ⟨hr.1, hi⟩, fun p a => hp z.1 p r.1 a.1 hr.1 a.2 hi⟩

private theorem precision_frame (R : FmlIn T Γ) (P C F : CAssn T Γ) :
    (P.star (C.and (precision R))).star F = (P.star C).star (F.and (precision R)) := by
  apply Assn.ext
  intro γ
  ext z
  constructor
  · rintro ⟨x, f, ⟨p, c, hp, ⟨hc, h⟩, j⟩, hf, k⟩
    exact ⟨x, f, ⟨p, c, hp, hc, j⟩, ⟨hf, h⟩, k⟩
  · rintro ⟨x, f, ⟨p, c, hp, hc, j⟩, ⟨hf, h⟩, k⟩
    exact ⟨x, f, ⟨p, c, hp, ⟨hc, h⟩, j⟩, hf, k⟩

/-- Release with locally precise held and unheld ownership is admissible in
    the pinned calculus. The total-mode no-held requirement is unchanged. -/
theorem release_precise {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {m : WithTop ℕ} {O : Finset ℕ}
    {v : Tm S .pure Γ (.base T.lck)} {R : FmlIn T Γ} {F : CAssn T Γ}
    {μ : Mode} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ}
    (hn : μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CDer Sg 𝓔 Ax (.reg μ L r (((Ref.obsA T Γ m (O.erase R.lv)).star
      ((lockA q hq hq' v R).and (precision R))).star F) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.release v r) ((((Ref.obsA T Γ m O).star R.assn).star
      ((heldA q hq hq' v R).and (precision R))).star F) (𝓔.seq (𝓔.release v) ε)) := by
  rw [precision_frame] at hr ⊢
  exact .release μ hn hr

/-- Acquisition transports the same local precision fact to held ownership. -/
theorem acquire_precise {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {m : WithTop ℕ} {O : Finset ℕ}
    {v : Tm S .pure Γ (.base T.lck)} {R : FmlIn T Γ} {F : CAssn T Γ}
    {μ : Mode} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ}
    (hn : μ = .tot → Below R.lv m O)
    (hr : CDer Sg 𝓔 Ax (.reg μ L r ((((Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      ((heldA q hq hq' v R).and (precision R))).star F) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.acquire v r) (((Ref.obsA T Γ m O).star
      ((lockA q hq hq' v R).and (precision R))).star F) (𝓔.seq (𝓔.acquire v) ε)) := by
  rw [precision_frame] at hr ⊢
  exact .acquire μ hn hr

/-- The observation may return either bit when v = w, otherwise only the left bit. -/
private noncomputable def test (I : Ref.Model 𝔸 S W) {A : S.Ty} (v w : Tm S .pure Γ A) :
    Assn I (bit S :: Γ) := (Assn.eqTop (.inl .unit)).or (Assn.eq v w).wk

/-- Ignore the result of the observation and exit. -/
private noncomputable def probe (T : ThrModel I) {A : S.Ty} (v w : Tm S .pure Γ A) :
    CTm T Γ (.arr .unit) .reg := .observe (bit S) (test I v w) (.app .stoup .unit)

private theorem test_iff {A : S.Ty} (v w : Tm S .pure Γ A) (γ : I.env Γ) :
    ((test I v w).fam γ).Functional ↔ I.val v γ ≠ I.val w γ := by
  constructor
  · intro h e
    have he : (Sum.inl PUnit.unit : I.ty (bit S)) = Sum.inr PUnit.unit :=
      h (join_emp (SepAlg.emp : W)) (join_emp (SepAlg.emp : W)) (Or.inr e) (Or.inr e)
    cases he
  · intro hn _ _ _ _ _ _ _ _ _ a b
    exact (a.resolve_right hn).trans (b.resolve_right hn).symm

private theorem probe_subst {A : S.Ty} (v w : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (probe T v w).subst σ = probe T (v.subst σ) (w.subst σ) := by
  have e : (test I v w).substS σ.lift = test I (v.subst σ) (w.subst σ) := by
    apply Assn.ext
    rintro ⟨δ, b⟩
    show (test I v w).sat (I.substEnv σ.lift (δ, b)) = _
    rw [I.substEnv_lift]
    simp only [test, Assn.or, Assn.wk, Assn.eqTop, Assn.eq, Assn.pure, Assn.map, I.val_subst,
      Ref.Model.val]
  simp only [probe, CTm.subst, e, Tm.subst]

private theorem probe_type {A : S.Ty} {v w : Tm S .pure Γ A} {Q : CAssn T Γ}
    (h : ∀ γ : I.env Γ, I.val v γ ≠ I.val w γ) :
    CDer Sg 𝓔 Ax (.reg .part (.arr .unit .top Fx.one) (probe T v w) Q (𝓔.seq 𝓔.observe 𝓔.one)) := by
  apply CDer.conseq .part (P := (liftA T ((test I v w).subst (.inl .unit))).star .top)
  · apply CDer.observe .part (.inl .unit) (fun γ => (test_iff v w γ).2 (h γ))
    exact .conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
  · intro γ z _
    exact ⟨SepAlg.emp, z, ⟨Or.inl rfl, rfl, rfl⟩, trivial, join_comm (join_emp _)⟩

theorem product_expansion_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [] (.prod (bit S) .unit))
      (r : CTm T [.prod (bit S) .unit] (.arr .unit) .reg),
      accepts Sg 𝓔 Ax .top (r.subst₁ v) ∧
      ¬ accepts Sg 𝓔 Ax .top (.letpair v (r.subst Subst.pair)) := by
  let v : Tm S .pure [] (.prod (bit S) .unit) := .pair (.inl .unit) .unit
  let w : Tm S .pure [.prod (bit S) .unit] (.prod (bit S) .unit) := .pair (.inr .unit) .unit
  refine ⟨v, probe T (.var .z) w, ?_, ?_⟩
  · rw [CTm.subst₁, probe_subst]
    refine ⟨_, probe_type ?_⟩
    intro γ
    simp [v, w, Tm.subst, Subst.cons, Tm.up_pure, Ref.Model.val]
  · rintro ⟨_, h⟩
    have g := check_typing h PUnit.unit ⟨SepAlg.emp, trivial⟩
    rw [probe_subst] at g
    simp only [checks, probe] at g
    have bad := g ((PUnit.unit, Sum.inr PUnit.unit), PUnit.unit)
    apply (test_iff _ _ _).1 bad
    simp [w, Subst.pair, Subst.cons, Tm.subst, Tm.up_pure, Ref.Model.val, Ref.Model.var]

theorem sum_expansion_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [] (.sum (bit S) .unit))
      (r : CTm T [.sum (bit S) .unit] (.arr .unit) .reg),
      accepts Sg 𝓔 Ax .top (r.subst₁ v) ∧ ¬ accepts Sg 𝓔 Ax .top (splitSum v r) := by
  let v : Tm S .pure [] (.sum (bit S) .unit) := .inl (.inl .unit)
  let w : Tm S .pure [.sum (bit S) .unit] (.sum (bit S) .unit) := .inl (.inr .unit)
  refine ⟨v, probe T (.var .z) w, ?_, ?_⟩
  · rw [CTm.subst₁, probe_subst]
    refine ⟨_, probe_type ?_⟩
    intro γ
    simp [v, w, Tm.subst, Subst.cons, Tm.up_pure, Ref.Model.val]
  · rintro ⟨_, h⟩
    have g := check_typing h PUnit.unit ⟨SepAlg.emp, trivial⟩
    simp only [splitSum, CTm.substTop, probe_subst] at g
    simp only [checks, v, Ref.Model.val, Sum.elim_inl, probe] at g
    have bad := g (PUnit.unit, Sum.inr PUnit.unit)
    apply (test_iff _ _ _).1 bad
    simp [w, Subst.cons, Tm.subst, Tm.up_pure, Ref.Model.val, Ref.Model.var]

theorem sum_contraction_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [bit S] (bit S))
      (r : CTm T [bit S, bit S] (.arr .unit) .reg) (Q : CAssn T [bit S]),
      accepts Sg 𝓔 Ax Q (splitSum v r) ∧ ¬ accepts Sg 𝓔 Ax Q (r.subst₁ v) := by
  let v : Tm S .pure [bit S] (bit S) := .var .z
  let w : Tm S .pure [bit S, bit S] (bit S) := .inr .unit
  let Q : CAssn T [bit S] := Assn.eqTop (.inl .unit)
  refine ⟨v, probe T (.var .z) w, Q, ?_, ?_⟩
  · refine ⟨𝓔.join (𝓔.seq 𝓔.observe 𝓔.one) 𝓔.one, .case _ ?_ ?_⟩
    · rw [CTm.substTop, probe_subst, 𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_observe, 𝓔.subst_one]
      apply probe_type
      intro γ
      simp [w, Subst.cons, Tm.subst, Tm.up_pure, Ref.Model.val]
    · rw [𝓔.wk_one]
      refine .conseq _ (.bot _) ?_
      rintro ⟨⟨γ, b⟩, a⟩ _ ⟨hb, ha⟩
      have h₁ : b = Sum.inl PUnit.unit := by
        change b = T.parts.val (.inl .unit) γ at hb
        simpa [Ref.Model.val] using hb
      have h₂ : b = Sum.inr a := by
        change T.parts.val v (γ, b) = Sum.inr a at ha
        simpa [v, Ref.Model.val, Ref.Model.var] using ha
      cases h₁.symm.trans h₂
  · rintro ⟨_, h⟩
    have g := check_typing h (PUnit.unit, Sum.inl PUnit.unit) ⟨SepAlg.emp, by simp [Q, Assn.eqTop, Assn.pure, Ref.Model.val]⟩
    rw [CTm.subst₁, probe_subst] at g
    simp only [checks, probe] at g
    have bad := g (PUnit.unit, Sum.inr PUnit.unit)
    apply (test_iff _ _ _).1 bad
    simp [v, w, Subst.cons, Tm.subst, Tm.up_pure, Ref.Model.val, Ref.Model.var]

/-- Reintroducing a value binder can expose an observation to more
    environments than substitution does. -/
theorem let_expansion_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [] (bit S)) (r : CTm T [bit S] (.arr .unit) .reg),
      accepts Sg 𝓔 Ax .top (r.subst₁ v) ∧ ¬ accepts Sg 𝓔 Ax .top (.let_ v r) := by
  let v : Tm S .pure [] (bit S) := .inl .unit
  let w : Tm S .pure [bit S] (bit S) := .inr .unit
  refine ⟨v, probe T (.var .z) w, ?_, ?_⟩
  · rw [CTm.subst₁, probe_subst]
    refine ⟨_, probe_type ?_⟩
    intro γ
    simp [v, w, Tm.subst, Subst.cons, Tm.up_pure, Ref.Model.val]
  · rintro ⟨_, h⟩
    have g := check_typing h PUnit.unit ⟨SepAlg.emp, trivial⟩
    apply (test_iff _ _ _).1 (g (PUnit.unit, Sum.inr PUnit.unit))
    simp [w, Ref.Model.val, Ref.Model.var]

/-- Equality at an inhabited precondition does not preserve typing.
    Here the distinguishing condition is functionality of an observation. -/
theorem local_rewrite_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v w : Tm S .pure [bit S] (bit S)) (r : CTm T [bit S, bit S] (.arr .unit) .reg)
      (Q : CAssn T [bit S]),
      (∃ γ, (Q.sat γ).Nonempty) ∧ (∀ γ, (Q.sat γ).Nonempty → I.val v γ = I.val w γ) ∧
      accepts Sg 𝓔 Ax Q (r.subst₁ v) ∧ ¬ accepts Sg 𝓔 Ax Q (r.subst₁ w) := by
  let v : Tm S .pure [bit S] (bit S) := .inl .unit
  let w : Tm S .pure [bit S] (bit S) := .var .z
  let b : Tm S .pure [bit S, bit S] (bit S) := .inr .unit
  let Q : CAssn T [bit S] := Assn.eq v w
  have hq : (Q.sat (PUnit.unit, Sum.inl PUnit.unit)).Nonempty := by
    refine ⟨SepAlg.emp, ?_⟩
    change T.parts.val v _ = T.parts.val w _
    simp [v, w, Ref.Model.val, Ref.Model.var]
  refine ⟨v, w, probe T (.var .z) b, Q, ⟨_, hq⟩, ?_, ?_, ?_⟩
  · rintro γ ⟨_, e⟩
    change T.parts.val v γ = T.parts.val w γ at e
    simpa only [T.val_eq] using e
  · rw [CTm.subst₁, probe_subst]
    refine ⟨_, probe_type ?_⟩
    intro γ
    simp [v, b, Tm.subst, Subst.cons, Tm.up_pure, Ref.Model.val]
  · rw [CTm.subst₁, probe_subst]
    rintro ⟨_, h⟩
    have g := check_typing h _ hq
    apply (test_iff _ _ _).1 (g (PUnit.unit, Sum.inr PUnit.unit))
    simp [w, b, Tm.subst, Subst.cons, Tm.up_pure, Ref.Model.val, Ref.Model.var]

end SSA.ConcurrentSyntax.Proofs
