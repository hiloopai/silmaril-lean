module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Erasure.Defs
public import Silmaril.Semantics.ElgotMonads.Thms

/-! # Finite may outcomes with primitive state -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Erasure (Primitive)
open LambdaSSA.Semantics.Interaction (Transfer)
open scoped Silmaril.Elgot.Nondet

universe u v

/-- A successful outcome includes the final primitive state. -/
abbrev May (σ : Type u) := StateT σ SetM

variable {σ α A V K : Type u} {F : Type v}

def returns (a : May σ A) (s : σ) (b : A) (t : σ) : Prop :=
  (b, t) ∈ₘ a.run s

def stuck : May σ A := fun _ => { _p | False }

/-- The atomic transitions of the positional evaluator. Conversely, any
relation on primitive calls and replies defines such a powerset model. -/
def transitions (raw : Primitive (May σ) F α) (f : F) (x : Value α) :=
  returns (raw f x)

/-- All results of the independent inductive evaluator, with no fuel bound. -/
def outcomes (raw : Primitive (May σ) F α) (env : Env α) (r : LambdaSSA.Region F) :
    May σ (Transfer α) :=
  fun s => { p | LambdaSSA.Semantics.Region.Eval (transitions raw) env r s p.1.1 p.1.2 p.2 }

/-- Execute the entry and follow a finite path of actual mutable transfers.
Each step reads the current register store and the current primitive state. -/
def paths [DecidableEq V] [DecidableEq K] (raw : Primitive (May σ) F α)
    (source : CFG V K F) (store : V → Value α) (s : σ)
    (out : CFG.Cyclic.Transfer V K (Value α)) (t : σ) : Prop :=
  let M := erasureModel raw stuck
  ∃ first mid, returns (CFG.Cyclic.enter M source store) s first mid ∧
    Silmaril.Elgot.Nondet.Runs (Silmaril.Elgot.StateT.body (CFG.Cyclic.step M source.blocks))
      (first, mid) (out, t)

/-- Exit numbering is applied only at the boundary, after the last write. -/
def rtlOutcomes [DecidableEq V] [DecidableEq K] (raw : Primitive (May σ) F α)
    (source : CFG V K F) (exits : List K) (store : V → Value α) : May σ (Transfer α) :=
  fun s => { p | ∃ out, paths raw source store s out p.2 ∧ treeExitNumber exits (obs out) = p.1 }

end Silmaril.Isotope.Bridge.NamedFlat.Normalization
