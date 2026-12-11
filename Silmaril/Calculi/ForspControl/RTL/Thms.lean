module

public import Silmaril.Calculi.ForspControl.RTL.Defs
public import Silmaril.Calculi.ForspControl.Thms
public import Silmaril.SSA.LambdaRTL.StatefulSSA.Thms
public import Silmaril.SSA.LambdaRTL.StatefulSSA.Loop.Thms

/-!
# End-to-end λRTL simulations

The label is numbered by `exit`, the model value is an atom, and the
entire final store is the Forsp world. Use an injective numbering if all
external labels must be distinguishable. Apply `Returns.run` to obtain
success in the shared executable machine.
-/

public section
namespace Silmaril.Calculi.ForspControl.RTL

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic (Transfer toPartModel)

variable {V K F α : Type} [DecidableEq V] [DecidableEq K] (m : Model F Option α)
  (exit : K → Nat) {σ : V → α} {out : Transfer V K α}

theorem region_sound {r : Region V K F} (h : r.evalRTL m σ = some out) :
    Returns (Forsp.graph (handler m)) (region exit r) σ
      (transfer (exit out.1) (.atom out.2.1)) out.2.2 :=
  ForspControl.region_sound (handler_supports _) (StatefulSSA.region_eval m input exit h)

theorem structured_sound {r : Loop.Region V K F} (h : out ∈ r.evalRTL (toPartModel m) σ) :
    Returns (Forsp.graph (handler m)) (structured exit r) σ
      (transfer (exit out.1) (.atom out.2.1)) out.2.2 :=
  ForspControl.region_sound (handler_supports _) (StatefulSSA.structured_mem m input exit h)

theorem graph_sound {g : CFG V K F} {fuel : Nat} (h : CFG.Cyclic.runFuel m g fuel σ = some out) :
    Returns (Forsp.graph (handler m)) (graph exit g) σ
      (transfer (exit out.1) (.atom out.2.1)) out.2.2 :=
  ForspControl.region_sound (handler_supports _) (StatefulSSA.graph_eval m input exit h)

theorem graph_mem {g : CFG V K F} (h : out ∈ CFG.Cyclic.run (toPartModel m) g σ) :
    Returns (Forsp.graph (handler m)) (graph exit g) σ
      (transfer (exit out.1) (.atom out.2.1)) out.2.2 :=
  ForspControl.region_sound (handler_supports _) (StatefulSSA.graph_mem m input exit h)

/-- The named lexical reading observes only the label and payload. This
corollary uses the repository's no-clobber criterion for agreement. -/
theorem lexical_sound {r : Loop.Region V K F} {result : K × α} (safe : r.NoClobber)
    (h : result ∈ r.evalSSA (toPartModel m) σ) :
    ∃ τ, Returns (Forsp.graph (handler m)) (structured exit r) σ
      (transfer (exit result.1) (.atom result.2)) τ := by
  obtain ⟨τ, hr⟩ := StatefulSSA.lexical_mem m input exit safe h
  exact ⟨τ, ForspControl.region_sound (handler_supports _) hr⟩

end Silmaril.Calculi.ForspControl.RTL
