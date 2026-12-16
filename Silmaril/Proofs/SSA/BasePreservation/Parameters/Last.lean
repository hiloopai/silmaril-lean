module

public import Silmaril.Proofs.SSA.BasePreservation.Parameters.Transport

/-! Preserve the final inference for a parameterized call. -/

public section

namespace SSA.BasePreservation.Parameters.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {j : Site.J N}
  {p : Code N Γ}

theorem last_subst (hs : Step (specs N) (HeapTypicality.effects N) Proven .replace j)
    (σ : Subst (ctx j) Δ) : Nonempty (Last N (subst (heapSubst N) j σ)) := by
  cases hs with
  | @replace Γ l L A P F Q c ε₀ ε₁ ε₂ r hc nb hp hq _ hl hr =>
    change Subst Γ Δ at σ
    let p : Code N Γ := ⟨A, P, Q, c, ε₀, nb, hp, hq⟩
    let a : Call p Δ := ⟨σ, l, L.substS σ, F.substS σ, r.subst σ.lift⟩
    have h := substitute (embed hl) σ
    have g := substitute (embed hr) σ
    refine ⟨⟨Γ, Δ, p, a, ε₁, ε₂, hc, ?_, ?_, ?_⟩⟩
    · simp only [subst, ctx, RTm.subst, csubst] at h
      exact h
    · simp only [subst, ctx, RTm.subst, csubst, subst_skip, subst_ren_wk_lift] at g
      exact g
    · simp only [subst, RTm.subst, csubst, subst_skip, subst_ren_wk_lift]
      rfl

theorem base_of_producer (a : Call p Δ) {d e : Fx} (h : Producer p.Q p.c p.P)
    (hl : Proven (a.site d e).left) (hr : Proven (a.site d e).right) :
    Proven (a.site d e).equation := by
  obtain ⟨ε, hb, hc⟩ := producer_exit a.args p.exactPre h
  exact .replace a.r hc hb (fun _ => p.exactPre _) (subst_noChoice p.uniquePost a.args)
    (fun x => ⟨x, rfl⟩) hl hr

theorem base_of_avoids (a : Call p Δ) {d e : Fx} (h : ¬ Collision p.Q a.args)
    (hc : Proven (subst (heapSubst N) p.typing a.args))
    (hl : Proven (a.site d e).left) (hr : Proven (a.site d e).right) :
    Proven (a.site d e).equation := by
  simp only [Code.typing, subst, ctx, csubst, (commute_iff p.uniquePost a.args).mpr h] at hc
  exact .replace a.r hc p.nb (fun _ => p.exactPre _) (subst_noChoice p.uniquePost a.args)
    (fun x => ⟨x, rfl⟩) hl hr

end SSA.BasePreservation.Parameters.Proofs
