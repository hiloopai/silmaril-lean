module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Footprints.Replay
import all Silmaril.Proofs.SSA.BaseStructure.Standard.Replace

/-! Reuse the elimination of substitution instances from this topic's
`Standard.Replace`. The resulting derivations use the empty axiom table. -/

public section

namespace SSA.BaseStructure.Standard.Proofs.Footprints

open Ref SSA.Std BasePreservation Escape Standard.Footprints

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} {j : Site.J N}

theorem target (s : Site N) (d : Checked s.produce) (σ : Subst s.Γ Δ) :
    Proven (s.target σ s.ε₀) :=
  refine_exit σ (Mask.owned_of_exact s.exactPre) d

private abbrev Encoded (j : Site.J N) := On (instances N) (HeapTypicality.effects N) NoReplace j

private theorem earlier (h : Live.Tracked j) : Encoded j := by
  induction h with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | safe s h a b c _ _ _ => exact use_instances (fun σ => (Live.Tracked.safe s h a b c).substitute σ)
  | certified s h a b _ _ => exact use_instances (fun σ => (Live.Tracked.certified s h a b).substitute σ)

private theorem encodeSites (d : WithFootprints j) : Encoded j := by
  induction d with
  | previous h => exact earlier h
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | replace s hc _ _ il ir =>
    apply use_instances
    intro Δ σ
    exact s.reapply σ (target s hc σ) s.nb (apply_subst il σ) (apply_subst ir σ)

theorem derive (d : WithFootprints j) : Proven j := eliminate (toDer (encodeSites d))

theorem substitute (d : WithFootprints j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) :=
  apply_subst (encodeSites d) σ

end SSA.BaseStructure.Standard.Proofs.Footprints
