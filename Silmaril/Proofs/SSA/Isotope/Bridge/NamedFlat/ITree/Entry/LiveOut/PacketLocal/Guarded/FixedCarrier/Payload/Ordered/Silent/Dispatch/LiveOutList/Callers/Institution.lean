module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Defs
import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Payload.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Feedback.Elimination.Acceleration.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Syntax.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Dependent.Native.ExitUB.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat
open Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet internal_type)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent.Native (denote_exitContinuation)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration Head StateTransition blockPoint)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits exit_type)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
  (CodedModel Table)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes encodeValue)
open Identity (layout)
open Syntax (Payload StatePrimitives Primitives model emptyBindings)
open Relation (ReflTransGen TransGen)

attribute [local instance] requestTypes

universe v
variable {Φ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat} {σ : Type v}
  (p : Profile slots lit k) (configs : ConfigurationEnumeration (layout slots))
  (caller : Payload Bit) (prim : StatePrimitives Φ σ) (selected : Tag → Bool)

local notation "Rows" => layout slots
local notation "ExitsTy" => Exits (resultType k)
local notation "control" => p.machine.control (fun _ => false)

private theorem result_value (q : Packet Rows) (i : Tag) :
    (p.returnPacket caller q i).2.val =
      ((p.output q.1).eval ((emptyBindings.push caller).push q.2)).val := by
  have cast_value {A B : Syntax.Ty} (eq : A = B) (b : Payload A) :
      (cast (congrArg Payload eq) b).val = b.val := by cases eq; rfl
  exact cast_value (exit_type (A := resultType k) i).symm _

private def discharge (returns : Tag → Value Unit) : StateTransition Rows σ →
    (Packet Rows × σ) ⊕ Outcome (ExitsTy).length Unit σ
  | .exit i _ t => .inr (.ret i (returns i) t)
  | .repeat q t => .inl (q, t)
  | .fault t => .inr (.fault t)
  | .diverge => .inr .diverge

private def route : ((Packet Rows × σ) ⊕ Outcome (ExitsTy).length Unit σ) →
    Behaviour (Rows ++ ExitsTy).length Unit σ
  | .inl (q, t) => WithTop.some {Outcome.ret (Feedback.internal Rows ExitsTy q.1) q.2.val t}
  | .inr o => WithTop.some {Feedback.external Rows ExitsTy o}

private noncomputable def raw : Feedback.Run Rows ExitsTy Unit σ :=
  feedbackRun (.native (control).entryWithOutput)
    (fun i => .native (((control).row i).nativeWithOutput (p.output i))) (model prim (emptyBindings.push caller)).raw

set_option backward.isDefEq.respectTransparency false in
private theorem raw_step (q : Packet Rows) (s : σ) :
    raw p caller prim (blockPoint q s) =
      route (slots := slots) (k := k) (match (control).step caller q with
        | .inl next => .inl (next, s)
        | .inr head => discharge (k := k) (fun i => (p.returnPacket caller q i).2.val) (head.execute prim s)) := by
  obtain ⟨j, a⟩ := q
  let env := (emptyBindings.push caller).push a
  change denote (.native (((control).row j).nativeWithOutput (p.output j)))
    (extendModel (model prim (emptyBindings.push caller)).raw a.val) s = _
  rw [Syntax.denote_push prim _ a, ((control).row j).nativeWithOutput_step]
  have step : (control).step caller ⟨j, a⟩ = ((control).row j).step (fun _ => false) env := rfl
  rw [← step]
  cases (control).step caller ⟨j, a⟩ with
  | inl next => rfl
  | inr head =>
    dsimp only
    cases eq : head.execute prim s with
    | exit tag marked t =>
      dsimp only [route, discharge]
      exact congrArg (fun value => WithTop.some ({Feedback.external Rows ExitsTy (.ret tag value t)} : Set _))
        (result_value p caller ⟨j, a⟩ tag).symm
    | «repeat» next t => rfl
    | fault t => rfl
    | diverge => rfl

private def next (x : Packet Rows × σ) : (Packet Rows × σ) ⊕ Outcome (ExitsTy).length Unit σ :=
  discharge (k := k) (fun i => (p.machine.result configs caller x.1 i).2.val)
    ((p.machine.head configs caller selected x.1).execute prim x.2)

private theorem ready_route (q origin : Packet Rows) (s : σ)
    {head : Head (Recognize.signature Φ) Rows}
    (found : p.machine.scan caller configs.configs.length q = some (origin, head))
    (ready : (control).step caller origin = .inr head) :
    raw p caller prim (blockPoint origin s) =
      route (slots := slots) (k := k) (next p configs caller prim selected (q, s)) := by
  rw [raw_step, ready]
  have returnAt (i : Tag) : p.machine.result configs caller q i = p.returnPacket caller origin i := by
    unfold Machine.result
    rw [found]
    rfl
  unfold next
  cases head with
  | exit tag marked =>
    simp only [Machine.head, found, Head.execute, discharge]
    rw [returnAt]
  | diverge => simp only [Machine.head, found, Head.execute, discharge]
  | request f arg dest =>
    simp only [Machine.head, found, Head.execute]
    cases prim f arg s <;> rfl

private theorem normal_route (q : Packet Rows) (s : σ) :
    p.machine.feedback configs caller prim selected (blockPoint q s) =
      route (slots := slots) (k := k) (next p configs caller prim selected (q, s)) := by
  obtain ⟨j, a⟩ := q
  dsimp only [Machine.feedback, blockPoint]
  rw [dite_eq_left a.property]
  unfold next
  cases (p.machine.head configs caller selected ⟨j, a⟩).execute prim s with
  | exit tag marked t => rfl
  | «repeat» next t => rfl
  | fault t => rfl
  | diverge => rfl

private theorem close_route {f : Feedback.Run Rows ExitsTy Unit σ} {q : Feedback.Point (Rows).length Unit σ}
    {t : (Packet Rows × σ) ⊕ Outcome (ExitsTy).length Unit σ}
    (run : f q = route (slots := slots) (k := k) t) :
    Feedback.close f q = t.elim (fun x => Feedback.close f (blockPoint x.1 x.2))
      (fun o => WithTop.some {o}) := by
  cases t with
  | inl next => exact close_branch (R := Rows) (L := ExitsTy) (i := next.1.1) run
  | inr out => exact close_terminal (R := Rows) (L := ExitsTy) (o := out) run

private theorem silent_prefix {q origin : Packet Rows}
    (path : ReflTransGen (fun a b => (control).step caller a = .inl b) q origin) (s : σ) :
    ReflTransGen (Feedback.Branch (raw p caller prim)) (blockPoint q s) (blockPoint origin s) := by
  induction path with
  | refl => exact .refl
  | @tail a b _ step ih =>
    exact ih.tail ⟨b.1, b.2.val, s, rfl, by rw [raw_step, step]; rfl⟩

private theorem close_raw (q : Packet Rows) (s : σ) :
    Feedback.close (raw p caller prim) (blockPoint q s) =
      (next p configs caller prim selected (q, s)).elim
        (fun x => Feedback.close (raw p caller prim) (blockPoint x.1 x.2)) (fun o => WithTop.some {o}) := by
  cases scan : p.machine.scan caller configs.configs.length q with
  | none =>
    have exhausted : (control).scan caller configs.configs.length q = none := by
      rw [← p.machine.scan_head caller, scan]
      rfl
    obtain ⟨path, start, hops, _⟩ := (control).exhausted_replay configs caller q exhausted
    simp only [next, Machine.head, scan, Head.execute, discharge, Sum.elim_inr]
    rw [← start]
    exact close_infinite_of_singleton (R := Rows) (L := ExitsTy) (f := raw p caller prim)
      (fun n => blockPoint (path n) s) (fun n =>
        ⟨(path (n + 1)).1, (path (n + 1)).2.val, s, rfl, by rw [raw_step, hops]; rfl⟩)
  | some hit =>
    obtain ⟨origin, head⟩ := hit
    obtain ⟨prefixPath, ready⟩ := p.machine.scan_path caller scan
    refine Eq.trans ?_ (close_route (ready_route p configs caller prim selected q origin s scan ready))
    clear scan ready
    induction prefixPath with
    | refl => rfl
    | @tail prev dst _ edge ih =>
      refine ih.trans (close_branch (R := Rows) (L := ExitsTy) (i := dst.1) ?_)
      rw [raw_step, edge]
      rfl

private theorem raw_progress (q q' : Packet Rows) (s t : σ)
    (step : next p configs caller prim selected (q, s) = .inl (q', t)) :
    TransGen (Feedback.Branch (raw p caller prim)) (blockPoint q s) (blockPoint q' t) := by
  cases scan : p.machine.scan caller configs.configs.length q with
  | none => simp [next, Machine.head, scan, Head.execute, discharge] at step
  | some hit =>
    obtain ⟨origin, head⟩ := hit
    obtain ⟨prefixPath, ready⟩ := p.machine.scan_path caller scan
    refine TransGen.tail' (silent_prefix p caller prim prefixPath s) ⟨q'.1, q'.2.val, t, rfl, ?_⟩
    rw [ready_route p configs caller prim selected q origin s scan ready, step]
    rfl

private theorem close_normalized (q : Packet Rows) (s : σ) :
    Feedback.close (raw p caller prim) (blockPoint q s) =
      Feedback.close (p.machine.feedback configs caller prim selected) (blockPoint q s) := by
  refine Feedback.close_eq_of_segments (R := Rows) (L := ExitsTy) (raw p caller prim)
    (p.machine.feedback configs caller prim selected) (fun x : Packet Rows × σ => blockPoint x.1 x.2)
    (next p configs caller prim selected) (fun x => close_raw p configs caller prim selected x.1 x.2)
    (fun x => close_route (normal_route p configs caller prim selected x.1 x.2))
    (fun x y => raw_progress p configs caller prim selected x.1 y.1 x.2 y.2) ?_ (q, s)
  intro x y step
  exact .single ⟨y.1.1, y.1.2.val, y.2, rfl, by rw [normal_route, step]; rfl⟩

theorem packed_observes (M : CodedModel.{0,v} Φ Bit) (s : M.store) :
    denote (p.codedEntry selected).region (M.atEntry (p.codedEntry selected)) s =
      p.machine.observeAt configs M.caller ⟨0, M.caller⟩ M.handler s selected := by
  let env := emptyBindings.push M.caller
  have start : raw p M.caller M.handler (.entry s) =
      WithTop.some {Outcome.ret (Feedback.internal Rows ExitsTy 0) M.caller.val s} :=
    CFG.observe_jump (L := Rows ++ ExitsTy) M.handler env (Feedback.internal Rows ExitsTy 0) (internal_type 0) (.var 0) s
  change (denote (.native ((control).nativeWithOutput p.output)) (model M.handler env).raw s).bind _ = _
  unfold Table.nativeWithOutput
  rw [← denote_native_feedback]
  change (Feedback.close (raw p M.caller M.handler) (.entry s)).bind _ = _
  rw [close_branch (R := Rows) (L := ExitsTy) (i := 0) start]
  change (Feedback.close (raw p M.caller M.handler) (blockPoint ⟨0, M.caller⟩ s)).bind _ = _
  rw [close_normalized p configs M.caller M.handler selected, p.machine.observe_feedback]
  congr 1
  funext i a t
  exact denote_exitContinuation (Γ := [Bit]) (L := ExitsTy) (model M.handler env).raw selected i a t


section Named

open Silmaril.SSA.LambdaRTL (CFG)

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} [DecidableEq P.Instr]
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}
  (lower : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers target literals)
  (inventory : ConfigurationEnumeration (layout slots))
  (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V) (selectLeft selectRight : Tag → Bool)

omit [DecidableEq P.Instr] in
include inventory selectLeft in
theorem named_observes (ck : LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
    (M : CodedModel.{0,v} P.Instr Bit) (store : V → Value Runtime)
    (seedValue : store seed = encodeValue ULift.up M.caller.val) (s : M.store) :
    denote (ck.profile.codedEntry selectLeft).region (M.atEntry (ck.profile.codedEntry selectLeft)) s =
      LiveOutList.observeNamed source names registers store literals M.handler s selectLeft :=
  (packed_observes ck.profile inventory selectLeft M s).trans
    (ck.observe_normalized inventory M.caller store seedValue M.handler s selectLeft).symm

local notation "verdict" =>
  compareCallers? (some lower) (some upper) inventory replies stores stores' selectLeft selectRight

local notation "sentence" => refinementSentence lower upper selectLeft selectRight

local notation "cutoff" => callersCutoff lower upper inventory replies selectLeft selectRight

private theorem seeds_of_known {answer : Bool} (known : verdict = some answer) :
    ∀ c : Payload Bit, stores c seed = encodeValue ULift.up c.val ∧ stores' c seed = encodeValue ULift.up c.val := by
  classical
  by_contra bad
  have unknown := (compareCallers_none_iff lower upper inventory replies stores stores' selectLeft selectRight).mpr bad
  rw [known] at unknown
  cases unknown

omit [DecidableEq P.Instr] in
include inventory in
theorem sat_iff_named (M : CodedModel.{0,v} P.Instr Bit)
    (seedValue : stores M.caller seed = encodeValue ULift.up M.caller.val)
    (seedValue' : stores' M.caller seed = encodeValue ULift.up M.caller.val) :
    M.Sat sentence ↔ ∀ s : M.store,
      LiveOutList.observeNamed source names registers (stores M.caller) literals M.handler s selectLeft ≤
        LiveOutList.observeNamed target names registers (stores' M.caller) literals M.handler s selectRight := by
  unfold refinementSentence
  rw [CodedModel.sat_le_iff]
  exact forall_congr' fun s => by
    simp only [named_observes inventory selectLeft lower M _ seedValue s,
      named_observes inventory selectRight upper M _ seedValue' s]
    rfl

theorem accepts (yes : verdict = some true) (M : CodedModel.{0,v} P.Instr Bit) :
    M.Sat sentence := by
  obtain ⟨left, right⟩ := seeds_of_known lower upper inventory replies stores stores' selectLeft selectRight yes M.caller
  exact (sat_iff_named lower upper inventory stores stores' selectLeft selectRight M left right).mpr
    (compareCallers_acceptance_sound lower upper inventory replies stores stores' selectLeft selectRight yes M.caller M.handler)

theorem rejects (no : verdict = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff) (s : Fin cutoff),
      let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
      ¬ M.Sat sentence ∧
        ¬ denote (lower.profile.codedEntry selectLeft).region (M.atEntry (lower.profile.codedEntry selectLeft)) s ≤
          denote (upper.profile.codedEntry selectRight).region (M.atEntry (upper.profile.codedEntry selectRight)) s := by
  obtain ⟨c, handler, s, _, different⟩ :=
    compareCallers_rejection_witness lower upper inventory replies stores stores' selectLeft selectRight no
  obtain ⟨left, right⟩ := seeds_of_known lower upper inventory replies stores stores' selectLeft selectRight no c
  let M : CodedModel P.Instr Bit := ⟨Fin cutoff, c, handler⟩
  exact ⟨c, handler, s,
    fun sat => different ((sat_iff_named lower upper inventory stores stores' selectLeft selectRight M left right).mp sat s),
    fun le => different ((named_observes inventory selectLeft lower M _ left s).symm ▸
      (named_observes inventory selectRight upper M _ right s).symm ▸ le)⟩

end Named

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Institution
