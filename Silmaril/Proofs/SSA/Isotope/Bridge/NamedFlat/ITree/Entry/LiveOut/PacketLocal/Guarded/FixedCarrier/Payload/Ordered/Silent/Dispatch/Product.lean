module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Product.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Product.Observer.Defs
import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Syntax.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat
open Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (Head HeadObserver ConfigurationEnumeration ReplyEnumeration StateTransition blockPoint)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
  (head_sound head_witness)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)
open Syntax (Payload StatePrimitives)

attribute [local instance] requestTypes

universe v

variable {Φ : Type} {slots : List Bool}
  (p : PacketDispatch.Profile Φ slots) (configs : ConfigurationEnumeration (layout slots))
  (caller : Payload Bit)

open Silmaril.Elgot.ITree (ret vis diverge)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet unpack)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload
  (head_feedback_mapState)
open Syntax (Primitives)

private theorem feedback_step {σ : Type v} (prim : StatePrimitives Φ σ)
    (selected : Tag → Bool) (q : Packet (layout slots)) (s : σ) :
    p.feedback configs caller prim selected (blockPoint q s) =
      match (p.head configs caller selected q).execute prim s with
      | .exit i _ t => WithTop.some {Feedback.external (layout slots) Outputs (.ret i (p.result configs caller q i).2.val t)}
      | .repeat next t => WithTop.some {Outcome.ret (Feedback.internal (layout slots) Outputs next.1) next.2.val t}
      | .fault t => WithTop.some {Outcome.fault t}
      | .diverge => WithTop.some {Outcome.diverge} := by
  obtain ⟨i, value, typed⟩ := q
  exact dite_eq_left typed

private theorem return_tag (q : Packet (layout slots)) (i : Tag) :
    (p.result configs caller q i).1 = i := by
  unfold PacketDispatch.Profile.result
  split
  · rename_i pair found
    unfold PacketDispatch.Profile.returnPacket
    split <;> rfl
  · rfl

private theorem observe_feedback {σ : Type v} (prim : StatePrimitives Φ σ)
    (selected : Tag → Bool) (q : Packet (layout slots)) (s : σ) :
    p.observeAt configs caller q prim s selected =
      (Feedback.close (p.feedback configs caller prim selected) (blockPoint q s)).bind
        (fun i a t => if selected i then ⊤ else WithTop.some {Outcome.ret i a t}) := by
  refine observe_head_feedback (A := PayloadType) (p.head configs caller selected) (p.result configs caller)
    (return_tag p configs caller) selected prim (p.feedback configs caller prim selected) ?_ (p.tree configs caller) ?_
    (constructorDecoder PayloadType) constructorDecoder_return q s
  · intro q s
    have step := feedback_step p configs caller prim selected q s
    cases h : (p.head configs caller selected q).execute prim s <;> simpa only [h] using step
  intro q
  rw [p.tree_root caller configs q]
  cases eq : p.scan caller configs.configs.length q with
  | none => simp only [PacketDispatch.Profile.head, eq]
  | some result =>
    obtain ⟨origin, head⟩ := result
    cases head <;> simp only [PacketDispatch.Profile.head, PacketDispatch.Profile.result, eq]

noncomputable def observer (selected : Tag → Bool) :
    HeadObserver.{0,v} (Recognize.signature Φ) (layout slots) where
  head := p.head configs caller selected
  returnValue := fun q i => (p.result configs caller q i).2.val
  observe := fun prim q s => p.observeAt configs caller q prim s selected
  step := by
    intro σ prim q s
    rw [p.observe_step caller configs q]
    cases eq : p.scan caller configs.configs.length q with
    | none => simp only [PacketDispatch.Profile.head, eq, Head.execute]
    | some result =>
      obtain ⟨origin, head⟩ := result
      cases head with
      | exit tag marked =>
        have eqResult : p.result configs caller q tag = p.returnPacket caller origin tag := by
          unfold PacketDispatch.Profile.result
          rw [eq]
        simp only [PacketDispatch.Profile.head, eq, Head.execute]
        exact congrArg (fun a : Packet Outputs =>
          if selected tag then ⊤ else WithTop.some {Outcome.ret tag a.2.val s}) eqResult.symm
      | diverge => simp only [PacketDispatch.Profile.head, eq, Head.execute]
      | request f arg next =>
        simp only [PacketDispatch.Profile.head, eq, Head.execute]
        cases prim f arg s <;> rfl
  infinite := by
    intro σ prim q s steps
    have loop := close_infinite_of_singleton (f := p.feedback configs caller prim selected)
      (fun n => blockPoint (q n) (s n))
      (fun n => ⟨(q (n + 1)).1, (q (n + 1)).2.val, s (n + 1), rfl, by
        rw [feedback_step, steps]⟩)
    rw [observe_feedback p configs caller, loop]
    exact Syntax.diverge_bind _
  mapState := by
    intro σ τ e prim other agree q s
    rw [observe_feedback p configs caller, observe_feedback p configs caller]
    refine head_feedback_mapState (A := PayloadType) (p.head configs caller selected)
      (fun q i => (p.result configs caller q i).2.val) e prim other agree
      (p.feedback configs caller prim selected) (p.feedback configs caller other selected)
      ?_ ?_ selected q s
    · intro q s
      have step := feedback_step p configs caller prim selected q s
      cases h : (p.head configs caller selected q).execute prim s <;> simpa only [h] using step
    · intro q s
      have step := feedback_step p configs caller other selected q s
      cases h : (p.head configs caller selected q).execute other s <;> simpa only [h] using step

section Named

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {seed first second : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : PacketDispatch.Checked (P := P) (seed := seed) (first := first) (second := second) (names := names) source literals)
  (upper : PacketDispatch.Checked (P := P) (seed := seed) (first := first) (second := second) (names := names) target literals)
  (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (store store' : V → Value Runtime) (selected selected' : Tag → Bool)

local notation "verdict" => PacketDispatch.compare? (some lower) (some upper) configs replies caller store store' selected selected'
local notation "cutoff" => lower.profile.productCutoff configs caller upper.profile replies selected selected'

theorem none_iff :
    verdict = none ↔ Silent.matchesCaller caller (store seed) = false ∨
      Silent.matchesCaller caller (store' seed) = false := by
  unfold PacketDispatch.compare?
  cases Silent.matchesCaller caller (store seed) <;>
    cases Silent.matchesCaller caller (store' seed) <;> simp

theorem accepts {σ : Type v} (yes : verdict = some true)
    (prim : StatePrimitives P.Instr σ) (s : σ) :
    Identity.observeNamedNumbered source names first second store literals prim s selected ≤
      Identity.observeNamedNumbered target names first second store' literals prim s selected' := by
  change (if Silent.matchesCaller caller (store seed) && Silent.matchesCaller caller (store' seed) then
    some (lower.profile.checkProduct configs caller upper.profile replies selected selected') else none) = _ at yes
  split at yes
  · rename_i gate
    obtain ⟨firstOk, secondOk⟩ := Bool.and_eq_true_iff.mp gate
    rw [lower.observe_normalized store caller configs ((Silent.matchesCaller_iff _ _).mp firstOk),
      upper.observe_normalized store' caller configs ((Silent.matchesCaller_iff _ _).mp secondOk)]
    apply head_sound (replies := replies) (left := configs) (right := configs) (observer lower.profile configs caller selected) (observer upper.profile configs caller selected')
      (⟨0, caller⟩, ⟨0, caller⟩) _ prim s
    exact Option.isNone_iff_eq_none.mp (Option.some.inj yes)
  · cases yes

theorem rejects (bad : verdict = some false) :
    ∃ (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
      ¬ Identity.observeNamedNumbered source names first second store literals prim s selected ≤
        Identity.observeNamedNumbered target names first second store' literals prim s selected' := by
  change (if Silent.matchesCaller caller (store seed) && Silent.matchesCaller caller (store' seed) then
    some (lower.profile.checkProduct configs caller upper.profile replies selected selected') else none) = _ at bad
  split at bad
  · rename_i gate
    obtain ⟨firstOk, secondOk⟩ := Bool.and_eq_true_iff.mp gate
    have wrong := Option.some.inj bad
    unfold PacketDispatch.Profile.checkProduct at wrong
    obtain ⟨prim, s, separates⟩ := head_witness (observer lower.profile configs caller selected)
      (observer upper.profile configs caller selected') (start := (⟨0, caller⟩, ⟨0, caller⟩))
      (replies := replies) (left := configs) (right := configs) (n := cutoff) le_rfl
      (Option.isNone_eq_false_iff.mp wrong)
    refine ⟨prim, s, ?_⟩
    rw [lower.observe_normalized store caller configs ((Silent.matchesCaller_iff _ _).mp firstOk),
      upper.observe_normalized store' caller configs ((Silent.matchesCaller_iff _ _).mp secondOk)]
    exact separates
  · cases bad

theorem cutoff_iff (seedValue : store seed = Recognize.encodeValue ULift.up caller.val)
    (seedValue' : store' seed = Recognize.encodeValue ULift.up caller.val) :
    verdict = some true ↔
      ∀ (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
        Identity.observeNamedNumbered source names first second store literals prim s selected ≤
          Identity.observeNamedNumbered target names first second store' literals prim s selected' := by
  refine ⟨fun yes => accepts configs caller lower upper replies store store' selected selected' yes, ?_⟩
  intro valid
  cases out : verdict with
  | none =>
    obtain h | h := (none_iff configs caller lower upper replies store store' selected selected').mp out
    · rw [(Silent.matchesCaller_iff _ _).mpr seedValue] at h
      cases h
    · rw [(Silent.matchesCaller_iff _ _).mpr seedValue'] at h
      cases h
  | some result =>
    cases result with
    | true => rfl
    | false =>
      obtain ⟨prim, s, separates⟩ := rejects configs caller lower upper replies store store' selected selected' out
      exact (separates (valid prim s)).elim

theorem accepts_iff (seedValue : store seed = Recognize.encodeValue ULift.up caller.val)
    (seedValue' : store' seed = Recognize.encodeValue ULift.up caller.val) :
    verdict = some true ↔
      ∀ (σ : Type) (prim : StatePrimitives P.Instr σ) (s : σ),
        Identity.observeNamedNumbered source names first second store literals prim s selected ≤
          Identity.observeNamedNumbered target names first second store' literals prim s selected' :=
  ⟨fun yes _ => accepts configs caller lower upper replies store store' selected selected' yes,
    fun all => (cutoff_iff configs caller lower upper replies store store' selected selected' seedValue seedValue').mpr (all _)⟩

end Named

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
