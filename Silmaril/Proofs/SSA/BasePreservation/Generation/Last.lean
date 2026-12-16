module

public import Silmaril.Proofs.SSA.BasePreservation.Generation.Test

/-! The equation determines the hidden producer contract. Generalizes
Silmaril's `BaseStructure.Standard.ghost_no_last_replace`. -/

public section

namespace SSA.BasePreservation.Generation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}

theorem necessary (s : Site N) (h : Step (specs N) (HeapTypicality.effects N) Proven .replace s.equation) :
    ∃ ε : Fx, ε.nb ∧ Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) s.c s.P ε) := by
  generalize he : s.equation = j at h
  cases h with
  | @replace Γ l L A P F Q c ε₀ ε ε' r hc hn _ _ _ _ _ =>
    unfold Site.equation at he
    injection he with hΓ hl hL ec es eP
    subst Γ
    subst l
    cases hL
    injection ec with _ _ hA _ _ hc'
    injection hA with hA
    subst A
    have hcc := eq_of_heq hc'
    subst c
    unfold statement at es
    injection es with _ _ _ hp eq
    injection eq with _ _ he
    injection he with _ _ _ hq hr'
    have ep : s.P = P := Assn.ext fun γ => congrArg (fun U => U.sat (γ, PUnit.unit)) hp
    have eqQ : s.Q = Q := by
      refine Assn.ext fun ⟨⟨γ, a⟩, b⟩ => ?_
      have e := congrArg (fun U => U.sat (((γ, PUnit.unit), a), b)) hq
      simp only [Assn.ren, Assn.map] at e
      rwa [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at e
    rw [← ep, ← eqQ] at hc
    exact ⟨ε₀, hn, hc⟩

theorem last_iff (s : Site N) (hl : Proven s.left) (hr : Proven s.right) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace s.equation ↔
      ∃ ε : Fx, ε.nb ∧ Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) s.c s.P ε) :=
  ⟨necessary s, fun ⟨_, hn, hc⟩ => .replace s.r hc hn s.exactPre s.uniquePost (fun x => ⟨x, rfl⟩) hl hr⟩

theorem no_last (a : Parameters.Call (Test.code N) [Addr]) {d e : Fx} :
    ¬ Step (specs N) (HeapTypicality.effects N) Proven .replace (a.site d e).equation := by
  intro h
  obtain ⟨ε, _, hc⟩ := necessary _ h
  have args : a.args = Subst.ofRen Ren.wk := by funext A v; cases v
  simp only [Parameters.Call.site, Test.code, args, ← wk_eq_subst] at hc
  exact ghost_no_fresh N .tot ε hc

theorem last_subst_iff (s : Site N) (σ : Subst s.Γ Δ)
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace (subst (heapSubst N) s.equation σ) ↔
      ∃ ε : Fx, ε.nb ∧ Proven (s.target σ ε) := by
  let p : Parameters.Code N s.Γ := ⟨s.A, s.P, s.Q, s.c, s.ε₀, s.nb, s.exactPre, s.uniquePost⟩
  let a : Parameters.Call p Δ := ⟨σ, s.l, s.L.substS σ, s.F.substS σ, s.r.subst σ.lift⟩
  simp only [Site.left, Site.right, Site.equation, subst, ctx, statement, RTm.subst, csubst, subst_skip,
    subst_ren_wk_lift] at hl hr ⊢
  exact last_iff (a.site s.ε₁ s.ε₂) hl hr

end SSA.BasePreservation.Generation.Proofs
