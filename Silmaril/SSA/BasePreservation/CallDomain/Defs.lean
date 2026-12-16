module

public import Silmaril.SSA.BasePreservation.Live.Thms

/-!
# The caller's domain in one-name replacement

New base S2 results for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. No rule or contract is changed.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.CallDomain

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

/-- Require that the assertion admits a heap at this environment. -/
def enabled (P : Assn (model N) Γ) : Assn (model N) Γ :=
  .pure (fun γ => (P.sat γ).Nonempty)
    (fun π γ ⟨w, hw⟩ => ⟨π • w, P.smul_mem π γ w hw⟩)

def except (P Q : Assn (model N) Γ) : Assn (model N) Γ :=
  ⟨fun γ => P.sat γ \ Q.sat γ, fun π γ w h =>
    ⟨P.smul_mem π γ w h.1, fun e => h.2 ((Q.mem_smul_iff π γ w).mp e)⟩⟩

variable (s : Site N) (σ : Subst s.Γ Δ)

/-- The full input, including the frame actually required by the caller. -/
def input : Assn (model N) Δ := (s.P.substS σ).star (s.F.substS σ)

/-- A pure test. Some result and heap allowed by the transported promise
are excluded by freshness in the new context. -/
def changed : Assn (model N) Δ :=
  enabled (except ((freshExit s.Q).substS σ.lift) (freshExit (s.Q.substS σ.lift.lift))).ex

/-- Restrict only the equation's input, keeping both transported programs and the actual exits. -/
def compare (D : Assn (model N) Δ) : Site.J N :=
  .eqReg (s.L.substS σ) ((RTm.slet (.lam s.r) s.c).subst σ)
    ((statement s.P s.Q s.r).subst σ) D

/-- The part of the equation that might require a different proof after reindexing. -/
def remaining : Site.J N := compare s σ ((input s σ).and (changed s σ))

/-- The caller has a compatible frame for every producer input.
Every successful run leaves a live private name. -/
def AlwaysLive : Prop :=
  ∀ γ p, p ∈ s.P.sat γ → (∃ f w, f ∈ s.F.sat γ ∧ SepAlg.Join p f w) ∧ ¬ Live.Unbound s γ p

/-- Restrict the original precondition to live, callable inputs.
One extra location tests whether the promise ever changes here. -/
def core : Site N :=
  { s with
    P := (s.P.and (enabled (s.P.star s.F))).and (changed s (Subst.ofRen (Ren.wk (A := Addr)))).ex
    exactPre := fun γ _ h _ k => s.exactPre γ h.1.1 k.1.1 }

end SSA.BasePreservation.CallDomain
