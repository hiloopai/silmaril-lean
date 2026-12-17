module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Producer

/-! Adapt the auxiliary schema proof of `Escape.Covered.substitute`.
The instances are ordinary derivations, including for nested replacements.
No region equation is added to the public judgment. -/

public section
namespace SSA.BasePreservation.ProtectedNames.Proofs
open Ref SSA.Std BaseStructure Escape Standard Standard.Footprints

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} {j : Site.J N}

private def schema (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with
    ax := fun L r t P => ∀ {Δ : Ctx sig} (σ : Subst _ Δ),
      Proven (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) (P.substS σ)) }

private abbrev Encoded (j : Site.J N) := On (schema N) (HeapTypicality.effects N) NoReplace j

private theorem eliminate (h : Der (schema N) (HeapTypicality.effects N) j) : Proven j := by
  induction h with
  | ax σ F he => exact .frameEq (he σ) F
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem ordinary {b : Rule} (hn : NoReplace b)
    (h : Step (specs N) (HeapTypicality.effects N) Encoded b j) : Encoded j := by
  cases h with
  | ax _ _ he => exact he.elim
  | _ => rule_by_tag SSA.BaseStructure.On <;> assumption

private theorem instanceAt (h : Encoded j) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) :=
  eliminate (toDer (on_subst (heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) h σ (fun e => (e rfl).elim)))

private theorem encodeSite (s : Site N)
    (h : ∀ {Δ : Ctx sig} (σ : Subst s.Γ Δ), Proven (subst (heapSubst N) s.equation σ)) :
    Encoded s.equation := by
  have e := On.ax (Sg := schema N) (𝓔 := HeapTypicality.effects N) (rules := NoReplace)
    (L₀ := s.L) (r := .slet (.lam s.r) s.c) (r' := statement s.P s.Q s.r) (P₀ := s.P.star s.F)
    (by unfold NoReplace; decide) (Subst.id s.Γ) .emp (@h)
  unfold Encoded Site.equation
  simpa only [LTyR.substS_id, Assn.substS_id, RuleCorrespondence.subst_identity, Std.star_emp, LTyR.star_emp] using e

private theorem earlier (h : Live.Tracked j) : Encoded j := by
  induction h with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | safe s h a b c _ _ _ => exact encodeSite s (fun σ => (Live.Tracked.safe s h a b c).substitute σ)
  | certified s h a b _ _ => exact encodeSite s (fun σ => (Live.Tracked.certified s h a b).substitute σ)

private theorem previous (d : WithFootprints j) : Encoded j := by
  induction d with
  | previous h => exact earlier h
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | replace s h a b _ _ => exact encodeSite s (fun σ => (WithFootprints.replace s h a b).substitute σ)

private theorem encode (d : Supported j) : Encoded j := by
  induction d with
  | previous h => exact previous h
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | replace s h _ _ _ c a b =>
    exact encodeSite s (fun σ =>
      s.reapply σ (target s σ (h σ) (instanceAt c σ)) trivial (instanceAt a σ) (instanceAt b σ))

theorem derive (d : Supported j) : Proven j := eliminate (toDer (encode d))

theorem substitute (d : Supported j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) :=
  instanceAt (encode d) σ

theorem substituteSites {ok : Site N → Prop}
    (solve : ∀ {Θ} (s : Site N), ok s → ∀ τ : Subst s.Γ Θ,
      Proven (subst (heapSubst N) s.produce τ) →
      Proven (subst (heapSubst N) (ProducerTest.equation (ProducerTest.code s)) τ))
    (d : WithSites ok j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) := by
  suffices ∀ {i : Site.J N}, WithSites ok i → Encoded i from instanceAt (this d) σ
  intro i a
  induction a with
  | previous h => exact encode h
  | infer hn h _ ih => exact ordinary hn (step_mono ih h)
  | replace s h _ _ _ c l r =>
    exact encodeSite s (fun τ => ProducerTest.substitute s τ (solve s h τ (instanceAt c τ))
      (instanceAt l τ) (instanceAt r τ))

end SSA.BasePreservation.ProtectedNames.Proofs
