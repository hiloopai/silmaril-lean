module

public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Forward
public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Statement

/-! Characterize transport at fixed arguments by all typed callers. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Escape Parameters RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
  {p : Code N Γ} {d e : Fx}

theorem spec_subst (σ : Subst Γ Δ) :
    (RTm.specTm P Q).subst σ = RTm.specTm (P.substS σ) (Q.substS σ.lift.lift) := by
  simp only [RTm.specTm, RTm.exit, RTm.subst, csubst, subst_skip, Tm.subst, Subst.lift, Tm.up_pure]

theorem specialized (p : Code N Γ) (σ : Subst Γ Δ) :
    subst (heapSubst N) (equation p) σ =
      .eqReg (.arr p.A .top .one) (p.c.subst σ) (RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift))
        (p.P.substS σ) := by
  simp only [equation, subst, csubst, spec_subst]
  rfl

theorem call (u : Parameters.Call p Δ) (h : Proven (subst (heapSubst N) (equation p) u.args))
    (a : Proven (u.site d e).left) (b : Proven (u.site d e).right) : Proven (u.site d e).equation := by
  rw [specialized] at h
  exact compare a b (h.frameEq u.F)

theorem callers_iff (σ : Subst Γ Δ)
    (h : Proven (.reg .part (.arr p.A .top .one) (p.c.subst σ) (p.P.substS σ) Fx.none)) :
    Proven (subst (heapSubst N) (equation p) σ) ↔
      ∀ (u : Parameters.Call p Δ), u.args = σ → ∀ d e,
        Proven (u.site d e).left → Proven (u.site d e).right → Proven (u.site d e).equation := by
  constructor
  · rintro g u rfl d e a b
    exact call u g a b
  · intro all
    let u : Parameters.Call p Δ := ⟨σ, .arr p.A, .arr p.A .top .one, .emp, RTm.exit (.var .z)⟩
    have a := identity_call h
    have b := (Endpoints.region (fun _ _ _ _ h => h) a).1
    have e := all u rfl .none .none
    simp only [u, Parameters.Call.site, Site.left, Site.right, Site.equation, Std.star_emp] at e
    rw [specialized]
    exact .transReg a.symmReg (e b (spec (fun _ => p.exactPre _)))

theorem substitute (s : Site N) (σ : Subst s.Γ Δ)
    (h : Proven (subst (heapSubst N) (equation (code s)) σ))
    (a : Proven (subst (heapSubst N) s.left σ)) (b : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) := by
  rw [specialized] at h
  simp only [Site.left, Site.right, Site.equation, subst, Standard.statement, RTm.subst, csubst,
    subst_skip, subst_ren_wk_lift] at a b ⊢
  exact compare a b (h.frameEq (s.F.substS σ))

theorem weaken (s : Site N) (B : sig.Ty) (h : Proven (wk B (equation (code s))))
    (a : Proven (wk B s.left)) (b : Proven (wk B s.right)) : Proven (wk B s.equation) := by
  rw [← wk_subst] at h a b ⊢
  exact substitute s _ h a b

end SSA.BasePreservation.ProducerTest.Proofs
