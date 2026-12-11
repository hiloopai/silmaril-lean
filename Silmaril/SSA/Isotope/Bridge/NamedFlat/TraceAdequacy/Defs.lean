module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Thms

/-! # Independent primitive paths in named and positional control flow -/

@[expose] public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy

open Normalization Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace
open Silmaril.SSA.LambdaRTL (CFG obs)
open Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths
open LambdaSSA.Semantics

universe u v
variable {V K F α S W : Type u} {G : Type v} {M : Type u → Type u} [Monad M] [Iterate M]

/-- Expose a primitive's stateful replies via an Elgot embedding. -/
def lifted (e : Embedding M (May S)) (prim : Erasure.Primitive M G α) :=
  transitions (fun f x => e.map (prim f x))

variable [Monoid W]

/-- Isotope's independent evaluator uses the accumulated log as state.
Each primitive nondeterministically chooses a reply and appends its log.
This definition uses only the primitive's outcome relation. -/
def emits (prim : Erasure.Primitive (Finite W) G α) (f : G) (x : Value α)
    (before : W) (y : Value α) (after : W) : Prop :=
  ∃ w, (y, w) ∈ (prim f x).outcomes ∧ before * w = after

/-- Collect the deductions of the actual positional evaluator from an
empty log. This also applies to regions outside the compilation image. -/
def positional (prim : Erasure.Primitive (Finite W) G α) (env : Env α) (r : LambdaSSA.Region G) :
    Finite W (Interaction.Transfer α) :=
  Finite.ofOutcomes {p | Region.Eval (emits prim) env r 1 p.1.1 p.1.2 p.2}

variable [DecidableEq V] [DecidableEq K] (E : TraceView M W)
  (zero : Failure M) (prim : Erasure.Primitive M F α)
  (g : CFG V K F) (exits : List K) (σ : V → Value α)

/-- Observe the first matching external position at a missing internal
label. All internal jumps still use the full mutable store. -/
def namedPaths : E.Observations (Interaction.Transfer α) :=
  rtlPaths E (erasureModel prim zero.bad) g σ (treeExitNumber exits ∘ obs)

def namedLeast : E.Observations (Interaction.Transfer α) :=
  rtlLeast E (erasureModel prim zero.bad) g σ (treeExitNumber exits ∘ obs)

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy
