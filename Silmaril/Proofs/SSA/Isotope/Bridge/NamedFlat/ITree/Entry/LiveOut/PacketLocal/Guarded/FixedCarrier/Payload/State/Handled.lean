module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.State.Handled.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Part.Thms
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Transport.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled

open Silmaril.Isotope (Value)
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled
open Silmaril.Elgot.ITree (cases_visible out_ret out_vis ret vis diverge)
open Silmaril.Isotope.LambdaSSA.UB.Overlay
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.TwoRequest (Exits)

attribute [local instance] Recognize.requestTypes

universe v

set_option backward.isDefEq.respectTransparency false in
theorem observe_feedback {Φ : Type} {σ : Type v} (prim : Syntax.StatePrimitives Φ σ)
    (decode : ExitDecoder) (tree : RunTree Φ) (s : σ) (selected : Fin Exits.length → Bool)
    (exitType : Syntax.Ty) :
    observe prim decode tree s selected exitType =
      decorateOn prim selected (observeOn prim tree s decode) exitType := by
  let invoke (x : RunTree Φ × σ) : Fin Loop.length × Value (RunTree Φ) × σ := (0, .atom x.1, x.2)
  have rows (x : RunTree Φ × σ) :
      feedbackOn prim decode (.block (invoke x).1 (invoke x).2.1 (invoke x).2.2) =
        match Handled.step prim decode x with
        | .inl q => WithTop.some ({Outcome.ret (Feedback.internal Loop Exits 0) (.atom q.1) q.2} : Set _)
        | .inr o => WithTop.some ({Feedback.external Loop Exits o} : Set _) := by
    obtain ⟨t, state⟩ := x
    dsimp only [invoke, feedbackOn]
    rcases cases_visible t with rfl | ⟨value, rfl⟩ | ⟨_, event, next, rfl⟩
    · simp [treeStepOn, Handled.step, terminalOn]
    · simp only [treeStepOn, Handled.step, out_ret, Part.some_dom, ↓reduceDIte, Part.get_some]
      cases decode value with
      | none => simp [terminalOn]
      | some a => cases a; simp [terminalOn]
    · cases event with
      | call op arg =>
        simp only [treeStepOn, Handled.step, out_vis, Part.some_dom, ↓reduceDIte, Part.get_some]
        cases prim op arg state <;> rfl
  have transport := Feedback.Graph.transitions_run (Handled.step prim decode) .diverge invoke id
    (feedbackOn prim decode) rfl (by intro x; cases h : Handled.step prim decode x <;> simpa only [h] using! rows x)
  have close := transport.close_eq (tree, s)
  rw [Feedback.close_ofRun, Feedback.Graph.close_iter] at close
  simp only [Set.image_id_eq, WithTop.map_id, id_eq, invoke] at close
  simp only [Handled.observe, observeOn, run, close, WithTop.map_coe]

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Handled
