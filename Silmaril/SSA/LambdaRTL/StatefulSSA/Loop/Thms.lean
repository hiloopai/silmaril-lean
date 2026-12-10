module

public import Silmaril.SSA.LambdaRTL.StatefulSSA.Loop.Defs
public import Silmaril.SSA.LambdaRTL.Loop.Thms
import Silmaril.Proofs.SSA.LambdaRTL.StatefulSSA.Loop

/-! # Finite outcomes of recursive named regions in operational λSSA -/

public section
namespace Silmaril.SSA.LambdaRTL.StatefulSSA

open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)
open CFG.Cyclic (Transfer toPartModel)

variable {V K F α : Type} [DecidableEq K]

/-- Extending the compiler to recursive regions preserves the acyclic code. -/
theorem structured_ofAcyclic (exit : K → Nat) (r : Region V K F) :
    structured exit (Loop.Region.ofAcyclic r) = region exit r :=
  Proofs.ofAcyclic exit r

variable [DecidableEq V] (m : Model F Option α) (env : Env α) (exit : K → Nat)
  {r : Loop.Region V K F} {σ : V → α}

/-- Every result of the recursive store semantics is attained by the
compiled region, including all register overwrites. -/
theorem structured_mem {out : Transfer V K α} (h : out ∈ r.evalRTL (toPartModel m) σ) :
    Eval (step m) env (structured exit r) σ (exit out.1) (.atom out.2.1) out.2.2 :=
  Proofs.structured_mem m env exit h

/-- The lexical semantics exposes only the label and payload. Under the
repository's no-clobber condition they survive the same compilation. -/
theorem lexical_mem {out : K × α} (safe : r.NoClobber) (h : out ∈ r.evalSSA (toPartModel m) σ) :
    ∃ τ, Eval (step m) env (structured exit r) σ (exit out.1) (.atom out.2) τ := by
  rw [← Loop.Region.evalObs_eq_evalSSA_part _ safe] at h
  obtain ⟨e, he, rfl⟩ := (Part.mem_map_iff obs).mp h
  exact ⟨e.2.2, structured_mem m env exit he⟩

end Silmaril.SSA.LambdaRTL.StatefulSSA
