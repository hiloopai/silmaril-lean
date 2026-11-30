module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Defs
public import Silmaril.Semantics.Elgot.Thms

/-! # Handling residual weak trees -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (out diverge)
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (unpack)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Exits)

attribute [local instance] Recognize.requestTypes

universe v

/-- Inspect one weak-tree root. A successful primitive reply resumes the
tree at its actual continuation with the updated handler state. -/
noncomputable def step {Φ : Type} {σ : Type v} (prim : Syntax.StatePrimitives Φ σ)
    (decode : ExitDecoder) (x : RunTree Φ × σ) :
    (RunTree Φ × σ) ⊕ Outcome Exits.length (RunTree Φ) σ := by
  classical
  exact if h : (out x.1).Dom then
    match (out x.1).get h with
    | .ret value =>
      match decode value with
      | some (i, payload) => .inr (.ret i (Recognize.encodeValue (fun _ => diverge) payload) x.2)
      | none => .inr .diverge
    | .vis (.call op arg) next =>
      match prim op arg x.2 with
      | .ret reply t => .inl (next (unpack reply), t)
      | .fault t => .inr (.fault t)
      | .diverge => .inr .diverge
  else .inr .diverge

/-- Follow visible replies by partial iteration over the residual tree
and handler state. An infinite sequence of replies has no terminal result. -/
noncomputable def run {Φ : Type} {σ : Type v} (prim : Syntax.StatePrimitives Φ σ)
    (decode : ExitDecoder) (tree : RunTree Φ) (s : σ) :
    Part (Outcome Exits.length (RunTree Φ) σ) :=
  iter (m := Part) (fun x => Part.some (step prim decode x).swap) (tree, s)

/-- Observe finite results and ordinary divergence, then apply the
existing native decoration to selected returns. -/
noncomputable def observe {Φ : Type} {σ : Type v} (prim : Syntax.StatePrimitives Φ σ)
    (decode : ExitDecoder) (tree : RunTree Φ) (s : σ) (selected : Fin Exits.length → Bool)
    (exitType : Syntax.Ty) : Behaviour Exits.length Unit σ :=
  let result := run prim decode tree s
  decorateOn prim selected
    (WithTop.some (projectOn '' {o | o ∈ result ∨ o = .diverge ∧ ¬ result.Dom})) exitType

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled
