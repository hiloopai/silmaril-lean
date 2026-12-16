module

public import Silmaril.Proofs.SSA.BasePreservation.Generation.Replacement
public import Silmaril.SSA.BasePreservation.Parameters.Thms

/-! Two ways to eliminate parameterized replacement at an actual call.
An intermediate label typing permits read-only invariance throughout. -/

public section

namespace SSA.BasePreservation.Generation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}

variable {ε δ : Fx} (s : Site N) {b : RTm (model N) s.Γ (.arr s.A) .reg}

/-- Use any proved producer equation at an exit broad enough for the replacement. -/
theorem interface {X : Assn (model N) (s.A :: s.Γ)}
    (he : Proven (.eqReg (.arr s.A X .one) s.c b s.P)) (hx : (freshExit s.Q).Entails X)
    (hk : Proven (.lab .part s.L (.lam s.r) (.arr s.A (X.star s.F.wk) δ)))
    (hr : Proven s.right) (hb : Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) b s.P ε)) (hn : ε.nb) :
    Proven s.equation := by
  have e := Der.frameEq he s.F
  have eg : Proven (.eqReg (.arr s.A (X.star s.F.wk) δ) s.c b (s.P.star s.F)) := .effEq e rfl
  have ec := Der.congSletReg (.reflLab hk) eg
  have t := Der.frameReg (Der.narrowReg (.forgetReg hb) (.arr hx (Fx.le_refl _))) s.F
  have t' := Der.thenReg t δ
  have hl := Der.sletReg hk (.narrowReg t' (.arr (fun _ _ h => h)
    ⟨fun a => a.2, fun a => a.2, fun a => a.2⟩))
  exact .transReg ec (.replace s.r hb hn s.exactPre s.uniquePost (fun x => ⟨x, rfl⟩) hl hr)

open Parameters
variable {p : Code N Γ} (a : Call p Δ) {v : RTm (model N) Γ (.arr p.A) .reg} {d e : Fx}

/-- Recode a producer inside the caller's left endpoint. -/
theorem call (g : Generate p.c v) (h : Producer p.Q v p.P)
    (hl : On (specs N) (HeapTypicality.effects N) NoInv (a.site d e).left)
    (hr : Proven (a.site d e).right) : Proven (a.site d e).equation := by
  obtain ⟨_, hn, hb⟩ := producer_exit a.args p.exactPre h
  exact local_change (a.site d e) (generate_subst g a.args) hl hr hb hn

/-- Only the producer equation must be substitution-stable. -/
theorem call_interface (h : Producer p.Q v p.P)
    (he : Live.Tracked (.eqReg (.arr p.A (freshExit p.Q) .one) p.c v p.P))
    (hk : Proven (.lab .part a.L (.lam a.r)
      (.arr p.A (((freshExit p.Q).substS a.args.lift).star a.F.wk) δ)))
    (hr : Proven (a.site d e).right) : Proven (a.site d e).equation := by
  obtain ⟨_, hn, hb⟩ := producer_exit a.args p.exactPre h
  have e' := he.substitute a.args
  simp only [subst, csubst] at e'
  exact interface (a.site d e) e' (target_subset a.args) hk hr hb hn

private theorem skip {X : sig.Ty} (r : RTm (model N) (A :: Γ) l .reg) :
    r.subst (Subst.ofRen (Ren.wk (A := X))).lift = r.ren Ren.wk.lift := by
  have h := wk_eq_subst (A := X) (RTm.lam r)
  change RTm.lam (r.ren Ren.wk.lift) = .lam (r.subst (Subst.ofRen Ren.wk).lift) at h
  injection h with _ _ _ hu
  exact hu.symm

private theorem statement_type {L : LTyR (model N) Γ l} {P F : Assn (model N) Γ}
    {Q : Assn (model N) (A :: Addr :: Γ)} {X : Assn (model N) (A :: Γ)} {r : RTm (model N) (A :: Γ) l .reg}
    (hp : HeapTypicality.Exact P) (hx : (freshExit Q).Entails X)
    (hk : Live.Tracked (.reg .part L.wk r (X.star F.wk) δ)) :
    Proven (.reg .part L (statement P Q r) (P.star F) Fx.none) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := .unit))
  let τ := Subst.ofRen (Ren.wk (Γ := .unit :: Γ) (A := Addr))
  have t := hk.substitute (σ.comp τ).lift
  simp only [subst, LTyR.substS_wk, ← subst_type_comp, σ, τ, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    Subst.lift_comp, ← subst_subst, skip] at t
  refine .subEffectReg (𝓔 := HeapTypicality.effects N)
    (ε := Fx.detNb.both (Fx.detNb.both (Fx.none.both δ))) ?_ (Fx.le_none _)
  refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both δ)) .unit ?_ ?_
  · intro γ w p u q v x y hj hh hu hv
    have hv' : u = v := hp γ hu hv
    cases hv'
    exact ⟨rfl, join_cancel hj hh⟩
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both δ)
    (.inhale (𝓔 := HeapTypicality.effects N) (ε := δ) (.conseq t ?_))
  rintro ⟨⟨⟨γ, i⟩, y⟩, x⟩ w ⟨q, f, hq, ⟨⟨hf, _⟩, hy⟩, hj⟩
  change q ∈ Q.sat ((model N).renEnv Ren.wk.lift.lift (((γ, i), y), x)) at hq
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at hq
  change Disjoint (supp (𝔸 := N) (show N from y)) (supp ((γ, i) : (model N).env (.unit :: Γ))) at hy
  rw [supp_name, supp_cons, Finset.disjoint_singleton_left] at hy
  have hq' := hx (γ, x) ((freshExit_iff γ x q).mpr ⟨y, fun h => hy (Finset.mem_union_left _ h), hq⟩)
  change w ∈ (X.star F.wk).sat ((model N).substEnv (σ.lift.comp τ.lift) (((γ, i), y), x))
  rw [Model.substEnv_comp, Model.substEnv_lift, Model.substEnv_lift]
  simp only [σ, τ, Model.substEnv_ofRen]
  rw [(model N).renEnv_wk (A := Addr), (model N).renEnv_wk (A := .unit)]
  exact ⟨q, f, hq', hf, hj⟩

/-- A substitution-stable caller body suffices to construct both endpoints. -/
theorem call_body (h : Producer p.Q v p.P)
    (he : Live.Tracked (.eqReg (.arr p.A (freshExit p.Q) .one) p.c v p.P))
    (hk : Live.Tracked (.reg .part a.L.wk a.r (((freshExit p.Q).substS a.args.lift).star a.F.wk) δ)) :
    Proven (a.site d e).equation := by
  have hr := statement_type (P := p.P.substS a.args) (fun _ => p.exactPre _) (target_subset a.args) hk
  exact call_interface (d := d) (e := .none) a h he (.lam (𝓔 := HeapTypicality.effects N) (ε := δ) hk.der) hr

end SSA.BasePreservation.Generation.Proofs
