module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Defs
import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat
open Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Table
open CFG.Dependent (Packet)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (Head ConfigurationEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
  (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)
open Syntax (Payload)

attribute [local instance] requestTypes

universe v
variable {Φ Ψ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}
  (e : Φ ≃ Ψ) (p : LiveOutList.Profile slots lit k)
  (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit)

local notation "Rows" => layout slots

def renameHead {R : List Syntax.Ty} :
    Head (Recognize.signature Φ) R → Head (Recognize.signature Ψ) R
  | .exit i selected => .exit i selected
  | .diverge => .diverge
  | .request f arg next => .request (e f) arg next

private theorem execute_rename {R : List Syntax.Ty} (M : CodedModel.{0,v} Ψ Bit)
    (head : Head (Recognize.signature Φ) R) (s : M.store) :
    (renameHead e head).execute M.handler s = head.execute (reduct e M).handler s := by
  cases head with
  | exit | diverge => rfl
  | request f arg next =>
    simp only [renameHead, Head.execute, reduct]
    cases M.handler (e f) arg s <;> rfl

private theorem terminal_tag {A : Syntax.Ty} {n : Nat} {avail : Available A n}
    (body : Terminal lit k avail) : (body.renameOpcode e).tag = body.tag := by
  induction body with
  | finish => rfl
  | write f bit agrees rest ih => exact ih

private theorem row_step {A : Syntax.Ty} {R : List Syntax.Ty}
    (row : LiveOutList.Row R A lit k) (env : Syntax.Bindings [A, Bit]) (selected : Tag → Bool) :
    (row.renameOpcode e).control.step selected env = (row.control.step selected env).map id (renameHead e) := by
  cases row with
  | terminal body =>
    dsimp only [LiveOutList.Row.renameOpcode, LiveOutList.Row.control]
    rw [terminal_tag e body]
    rfl
  | transfer row supported agrees =>
    cases row with
    | base row =>
      cases row with
      | jump => rfl
      | request => rfl
      | ret => cases supported
    | bitCase typed f bit left right =>
      simp only [LiveOutList.Row.renameOpcode, LiveOutList.Row.control, PacketDispatch.Row.control,
        LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Row.step]
      split <;> rfl

theorem step_rename (selected : Tag → Bool) (q : Packet Rows) :
    ((p.renameOpcode e).machine.control selected).step caller q =
      ((p.machine.control selected).step caller q).map id (renameHead e) :=
  row_step e (p q.1) ((Syntax.emptyBindings.push caller).push q.2) selected

private theorem scan_rename (n : Nat) (q : Packet Rows) :
    (p.renameOpcode e).machine.scan caller n q =
      (p.machine.scan caller n q).map (fun hit => (hit.1, renameHead e hit.2)) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Machine.scan, Machine.scan, step_rename e p caller]
    cases (p.machine.control (fun _ => false)).step caller q with
    | inl next => exact ih next
    | inr head => rfl

private theorem output_rename (j : Fin (Rows).length) :
    (p.renameOpcode e).output j = p.output j := by
  have terminal_output {A : Syntax.Ty} {n : Nat} {avail : Available A n} (body : Terminal lit k avail) :
      (body.renameOpcode e).output = body.output := by
    induction body with
    | finish => rfl
    | write f bit agrees body ih => exact ih
  unfold LiveOutList.Profile.output LiveOutList.Profile.renameOpcode
  cases p j with
  | terminal body => exact terminal_output body
  | transfer row supported agrees =>
    cases row with
    | base row => cases row with
      | jump | request => rfl
      | ret => cases supported
    | bitCase => rfl

private theorem result_rename (q : Packet Rows) (i : Tag) :
    (p.renameOpcode e).machine.result configs caller q i = p.machine.result configs caller q i := by
  unfold Machine.result
  rw [scan_rename e p caller]
  cases p.machine.scan caller configs.configs.length q with
  | none => rfl
  | some hit =>
    change packet i (((p.renameOpcode e).output hit.1.1).eval _) =
      packet i ((p.output hit.1.1).eval _)
    rw [output_rename]

private theorem head_rename (selected : Tag → Bool) (q : Packet Rows) :
    (p.renameOpcode e).machine.head configs caller selected q =
      renameHead e (p.machine.head configs caller selected q) := by
  unfold Machine.head
  rw [scan_rename e p caller]
  cases p.machine.scan caller configs.configs.length q with
  | none => rfl
  | some hit => obtain ⟨q, head⟩ := hit; cases head <;> rfl

private theorem feedback_rename (selected : Tag → Bool) (M : CodedModel.{0,v} Ψ Bit) :
    (p.renameOpcode e).machine.feedback configs M.caller M.handler selected =
      p.machine.feedback configs M.caller (reduct e M).handler selected := by
  funext point
  cases point with
  | entry s => rfl
  | block i a s =>
    dsimp only [Machine.feedback]
    split
    · rw [head_rename e p configs, execute_rename e M]
      cases (p.machine.head configs M.caller selected ⟨i, ⟨a, ‹_›⟩⟩).execute (reduct e M).handler s with
      | exit tag marked t => dsimp only; rw [result_rename e p configs M.caller]
      | «repeat» | fault | diverge => rfl
    · rfl

set_option backward.isDefEq.respectTransparency false in
include configs in
theorem packed_rename (selected : Tag → Bool) (M : CodedModel.{0,v} Ψ Bit) (s : M.store) :
    let target := (p.renameOpcode e).codedEntry selected
    let source := p.codedEntry selected
    denote target.region (M.atEntry target) s = denote source.region ((reduct e M).atEntry source) s := by
  dsimp only
  rw [(p.renameOpcode e).observe_codedEntry configs selected M s, p.observe_codedEntry configs selected (reduct e M) s]
  rw [(p.renameOpcode e).machine.observe_feedback configs M.caller M.handler selected _ s,
    p.machine.observe_feedback configs M.caller (reduct e M).handler selected _ s]
  rw [feedback_rename e p configs selected M]

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode
