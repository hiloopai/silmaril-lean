module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Defs
import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Scan
import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Steps
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Dependent.Native.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Syntax.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Dependent.Native.ExitUB.Thms
import Mathlib.Logic.Function.Iterate

import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Acceleration.Thms

public section

namespace Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch

open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.LambdaSSA.UB.Overlay
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree (RequestSignature)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration Head StateTransition blockPoint)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
open CFG.Dependent (Packet)
open CFG.Dependent.Native (withExitUB)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.TwoRequest (Exits)
open Syntax (Payload StatePrimitives model)
open Relation (ReflTransGen TransGen)

universe u v

variable {Φ : Type u} [HasTy Φ Syntax.Ty] {S : RequestSignature Φ} {R : List Syntax.Ty} {σ : Type v}

private noncomputable def continuation (f : Feedback.Run R Exits Unit σ) :
    StateTransition R σ → Behaviour Exits.length Unit σ
  | .exit i _ t => WithTop.some {Outcome.ret i .unit t}
  | .repeat q t => Feedback.close f (blockPoint q t)
  | .fault t => WithTop.some {Outcome.fault t}
  | .diverge => WithTop.some {Outcome.diverge}

private theorem close_step {f : Feedback.Run R Exits Unit σ} {p : Feedback.Point R.length Unit σ}
    {step : StateTransition R σ} (run : f p = step.routed) :
    Feedback.close f p = continuation f step := by
  cases step with
  | exit i marked t => exact close_terminal (R := R) (L := Exits) (o := .ret i .unit t) run
  | «repeat» q t => exact close_branch (i := q.1) run
  | fault t => exact close_terminal (R := R) (L := Exits) (o := .fault t) run
  | diverge => exact close_terminal (R := R) (L := Exits) (o := .diverge) run

theorem normalized_step (g : Table S R) (configs : ConfigurationEnumeration R)
    (caller : Payload (R.get g.entry)) (prim : StatePrimitives Φ σ) (p : Packet R) (s : σ) :
    g.normalizedFeedback configs caller prim (blockPoint p s) =
      ((g.head configs caller p).execute prim s).routed := by
  obtain ⟨i, a⟩ := p
  unfold Table.normalizedFeedback blockPoint
  exact dite_eq_left a.property

private theorem original_close_step (g : Table S R) (configs : ConfigurationEnumeration R)
    (caller : Payload (R.get g.entry)) (prim : StatePrimitives Φ σ) (p : Packet R) (s : σ) :
    Feedback.close (g.feedback caller prim) (blockPoint p s) =
      continuation (g.feedback caller prim) ((g.head configs caller p).execute prim s) := by
  cases found : g.scan caller configs.configs.length p with
  | none =>
    rw [Table.head, found]
    exact exhausts_close g configs caller prim p s found
  | some head =>
    obtain ⟨q, reaches, ready⟩ := scan_ready g caller _ p found
    rw [Table.head, found, close_silent g caller prim s reaches]
    exact close_step ((feedback_step g caller prim q s).trans (by rw [ready]; rfl))

private theorem original_progress (g : Table S R) (configs : ConfigurationEnumeration R)
    (caller : Payload (R.get g.entry)) (prim : StatePrimitives Φ σ) (p q : Packet R) (s t : σ)
    (next : (g.head configs caller p).execute prim s = .repeat q t) :
    TransGen (Feedback.Branch (g.feedback caller prim)) (blockPoint p s) (blockPoint q t) := by
  unfold Table.head at next
  cases found : g.scan caller configs.configs.length p with
  | none => simp [found, Head.execute] at next
  | some head =>
    have run : head.execute prim s = .repeat q t := by simpa only [found, Option.getD_some] using next
    obtain ⟨ready, reaches, exposes⟩ := scan_ready g caller _ p found
    have prefixPath : ReflTransGen (Feedback.Branch (g.feedback caller prim)) (blockPoint p s) (blockPoint ready s) := by
      clear exposes
      induction reaches with
      | refl => exact .refl
      | tail _ edge ih =>
        exact ih.tail ⟨_, _, s, rfl, (feedback_step g caller prim _ s).trans (by rw [edge]; rfl)⟩
    exact TransGen.tail' prefixPath ⟨q.1, q.2.val, t, rfl,
      (feedback_step g caller prim ready s).trans (by simp only [exposes]; rw [run]; rfl)⟩

theorem close_normalized (g : Table S R) (configs : ConfigurationEnumeration R)
    (caller : Payload (R.get g.entry)) (prim : StatePrimitives Φ σ) (p : Packet R) (s : σ) :
    Feedback.close (g.feedback caller prim) (blockPoint p s) =
      Feedback.close (g.normalizedFeedback configs caller prim) (blockPoint p s) := by
  let f := g.feedback caller prim
  let h := g.normalizedFeedback configs caller prim
  let point (x : Packet R × σ) := blockPoint x.1 x.2
  let execute (x : Packet R × σ) := (g.head configs caller x.1).execute prim x.2
  let next (x : Packet R × σ) : (Packet R × σ) ⊕ Outcome Exits.length Unit σ :=
    match execute x with
    | .repeat q t => .inl (q, t)
    | .exit i _ t => .inr (.ret i .unit t)
    | .fault t => .inr (.fault t)
    | .diverge => .inr .diverge
  have repeats (x y : Packet R × σ) (edge : next x = .inl y) : execute x = .repeat y.1 y.2 := by
    cases result : execute x <;> simp only [next, result, reduceCtorEq, Sum.inl.injEq] at edge
    obtain rfl := edge
    rfl
  refine Feedback.close_eq_of_segments (R := R) (L := Exits) f h point next ?_ ?_ ?_ ?_ (p, s)
  · intro x
    rw [show Feedback.close f (point x) = continuation f (execute x) from
      original_close_step g configs caller prim x.1 x.2]
    unfold next
    cases execute x <;> rfl
  · intro x
    rw [show Feedback.close h (point x) = continuation h (execute x) from
      close_step (normalized_step g configs caller prim x.1 x.2)]
    unfold next
    cases execute x <;> rfl
  · intro x y edge
    have run := repeats x y edge
    exact original_progress g configs caller prim x.1 y.1 x.2 y.2 run
  · intro x y edge
    have run := repeats x y edge
    exact .single ⟨y.1.1, y.1.2.val, y.2, rfl,
      (normalized_step g configs caller prim x.1 x.2).trans (congrArg StateTransition.routed run)⟩

theorem observe_step (g : Table S R) (configs : ConfigurationEnumeration R)
    (caller : Payload (R.get g.entry)) (prim : StatePrimitives Φ σ) (p : Packet R) (s : σ) :
    g.observeAt configs caller prim p s =
      match (g.head configs caller p).execute prim s with
      | .exit i _ t => if g.selected i then ⊤ else WithTop.some {Outcome.ret i .unit t}
      | .repeat q t => g.observeAt configs caller prim q t
      | .fault t => WithTop.some {Outcome.fault t}
      | .diverge => WithTop.some {Outcome.diverge} := by
  unfold Table.observeAt
  rw [close_step (normalized_step g configs caller prim p s)]
  cases (g.head configs caller p).execute prim s with
  | exit i marked t =>
    dsimp only [continuation]
    exact (Syntax.singleton_return_bind i .unit t _).trans
      (CFG.Dependent.Native.denote_exitContinuation (Γ := [R.get g.entry]) (L := Exits)
        (model prim (g.visible.bindings caller)).raw g.selected i .unit t)
  | «repeat» => rfl
  | fault =>
    simp [continuation, Behaviour.bind, Behaviour.possible]
    ext o
    cases o <;> simp [Outcome.bind]
  | diverge => exact Syntax.diverge_bind _

theorem observe_entry [DecidableEq Φ] (g : Table S R)
    (raw : CFG.Dependent.Native.Typed Φ [R.get g.entry] Exits) (checked : g.checkNative raw = true)
    (configs : ConfigurationEnumeration R) (caller : Payload (R.get g.entry))
    (prim : StatePrimitives Φ σ) (s : σ) :
    Shape.denote (withExitUB raw g.selected) (model prim (g.visible.bindings caller)) s =
      g.observeAt configs caller prim ⟨g.entry, caller⟩ s := by
  have same : raw = g.native := Subtype.ext (CFG.Dependent.Native.sameRegion_eq checked)
  subst raw
  change (denote (.native g.native) (model prim (g.visible.bindings caller)).raw s).bind _ = _
  rw [native_close g caller prim s, close_normalized g configs caller prim]
  rfl

end Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
