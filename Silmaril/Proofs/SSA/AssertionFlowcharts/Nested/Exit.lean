module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Induction

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open PureLoop.Proofs (chain rev)

namespace Route

theorem smul_inj (f : Route k A) (π : FinPerm N) (x : I.ty A) :
    f.inj I (π • x) = π • f.inj I x := by
  induction f with
  | here => rfl
  | left _ ih => exact congrArg Sum.inl (ih x)
  | right _ ih => exact congrArg Sum.inr (ih x)

/-- The evidence is needed only at inputs in the assertion. Distinct
routes then imply an empty assertion, even when the argument types coincide. -/
theorem jumps (E : PureEffects e) {P : Assn I Γ} {u : RTm I Γ l (.lab k)} (hu : Pure u)
    (f : Route k A) (g : Route k B) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (h : ∀ γ, (P.sat γ).Nonempty → f.inj I (I.val v γ) = g.inj I (I.val w γ)) :
    RegEq sg e (.app (f.proj u) v) (.app (g.proj u) w) P := by
  induction f generalizing B with
  | here =>
    cases g
    let r := RTm.app u.wk (.var .z)
    have sub (x : Tm S .pure Γ _) : r.subst₁ x = .app u x := by
      change RTm.app (u.wk.subst₁ x) _ = _
      rw [subst_wk hu]
      simp only [Tm.subst, Subst.cons, Tm.up_pure]
    have d (x : Tm S .pure Γ _) : Der sg e (.reg .part (free I Γ l) (r.subst₁ x) P e.one) := by
      rw [sub]; exact reg (r := .app u x) E hu P
    have q : RegEq sg e (r.subst₁ v) (r.subst₁ w) P :=
      ⟨_, .rewrite (r := r) (h1 := h) (d2 := d v) (d3 := d w)⟩
    rwa [sub, sub] at q
  | left f ih =>
    cases g with
    | left g => exact ih (u := .fst u) hu g v w (fun γ hp => Sum.inl.inj (h γ hp))
    | right g =>
      exact ⟨_, ControlEq.botEq.conseqEq (h2 := by intro γ x hx; cases h γ ⟨x, hx⟩)⟩
  | right f ih =>
    cases g with
    | right g => exact ih (u := .snd u) hu g v w (fun γ hp => Sum.inr.inj (h γ hp))
    | left g =>
      exact ⟨_, ControlEq.botEq.conseqEq (h2 := by intro γ x hx; cases h γ ⟨x, hx⟩)⟩

end Route

variable {r z : RTm I Γ l .reg} {P : Assn I Γ} (E : PureEffects e)
include E

/-- Change the identity continuation only on the exits reachable
from this input assertion, then absorb the region. -/
private theorem redirect (hr : Pure r) (hz : Pure z) {M : LTyR I Γ l} (hm : One M)
    (eq : LabEq sg e .stoup (const z l) M)
    (post : ∀ γ w, w ∈ P.sat γ → ∀ y, r.den γ = Tree.ret y → w ∈ M.at γ y)
    (h : ∀ γ w, w ∈ P.sat γ → Can z (r.den γ)) : RegEq sg e r z P := by
  have q := sub_reg E (u := (.stoup : RTm I Γ l (.lab l))) trivial (pure_const hz _) hr eq (typed_reg E hr hm post)
  rw [ssubst_id] at q
  exact chain q (absorb E hr z P hz h)

theorem diverges (hr : Pure r) (h : ∀ γ w, w ∈ P.sat γ → r.den γ = ⊥) :
    RegEq sg e r spin P := by
  obtain ⟨M, hm, no⟩ := record (I := I) (Γ := Γ) (k := l) (fun _ _ _ => False) (fun _ _ _ _ => id)
  have hz : Pure (spin (I := I) (Γ := Γ) (l := l)) := ⟨trivial, trivial⟩
  exact redirect E hr hz hm (empty_const E trivial hm (fun γ x w hw => (no γ x w).mp hw))
    (fun γ w hw y he => (Tree.bot_ne_ret y ((h γ w hw).symm.trans he)).elim) (fun _ _ _ => .inl rfl)

theorem exits (hr : Pure r) (f : Route l A) (v : Tm S .pure Γ A)
    (h : ∀ γ w, w ∈ P.sat γ → r.den γ = Tree.ret (f.inj I (I.val v γ))) :
    RegEq sg e r (.app (f.proj .stoup) v) P := by
  let z : RTm I Γ l .reg := .app (f.proj .stoup) v
  have hz : Pure z := f.pure (t := .stoup) trivial
  obtain ⟨M, hm, spec⟩ := record (I := I) (k := l) (fun γ x _ => x = f.inj I (I.val v γ)) (by
    rintro π γ x _ rfl
    rw [I.val_smul, Route.smul_inj])
  have eq : LabEq sg e .stoup (const z l) M := by
    refine ext_const E (t := .stoup) trivial hm (fun B g => ?_)
    change RegEq sg e _ (.app (f.proj .stoup).wk (v.ren Ren.wk)) _
    rw [Route.wk, Route.wk]
    apply Route.jumps E (u := (.stoup : RTm I (B :: Γ) l (.lab l))) trivial
    rintro ⟨γ, x⟩ ⟨w, hw⟩
    rw [I.val_ren, I.renEnv_wk, Route.pre_sat] at *
    simpa only [Model.val, Model.var] using (spec γ (g.inj I x) w).mp hw
  exact redirect E hr hz hm eq
    (fun γ w hw y he => (spec ..).mpr (Tree.ret_inj (he.symm.trans (h γ w hw))))
    (fun γ w hw => .inr ⟨_, h γ w hw⟩)

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
