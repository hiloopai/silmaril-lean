module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Observation

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open Recognize (Bit requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

universe v

variable {Φ Ψ Ω : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}

private theorem terminal_id {A : Syntax.Ty} {n : Nat} {avail : Available A n}
    (body : Terminal lit k avail) :
    body.renameOpcode (Equiv.refl Φ) = body := by
  induction body with
  | finish => rfl
  | write f bit agrees rest ih =>
    simp only [Terminal.renameOpcode, Equiv.refl_apply, ih]
    rfl

private theorem terminal_comp {A : Syntax.Ty} {n : Nat} {avail : Available A n}
    (body : Terminal lit k avail) (e : Φ ≃ Ψ) (f : Ψ ≃ Ω) :
    (body.renameOpcode e).renameOpcode f = body.renameOpcode (e.trans f) := by
  induction body with
  | finish => rfl
  | write op bit agrees rest ih =>
    simp only [Terminal.renameOpcode, Equiv.trans_apply, ih]
    rfl

private theorem row_id {A : Syntax.Ty} {R : List Syntax.Ty} (row : LiveOutList.Row R A lit k) :
    row.renameOpcode (Equiv.refl Φ) = row := by
  cases row with
  | terminal body => exact congrArg LiveOutList.Row.terminal (terminal_id body)
  | transfer row supported agrees =>
    cases row with
    | base row =>
      cases row with
      | jump | request => rfl
      | ret => cases supported
    | bitCase => rfl

private theorem row_comp {A : Syntax.Ty} {R : List Syntax.Ty} (row : LiveOutList.Row R A lit k)
    (e : Φ ≃ Ψ) (f : Ψ ≃ Ω) :
    (row.renameOpcode e).renameOpcode f = row.renameOpcode (e.trans f) := by
  cases row with
  | terminal body => exact congrArg LiveOutList.Row.terminal (terminal_comp body e f)
  | transfer row supported agrees =>
    cases row with
    | base row =>
      cases row with
      | jump | request => rfl
      | ret => cases supported
    | bitCase => rfl

theorem profile_id (p : LiveOutList.Profile slots lit k) :
    p.renameOpcode (Equiv.refl Φ) = p :=
  funext fun i => row_id (p i)

theorem profile_comp (p : LiveOutList.Profile slots lit k) (e : Φ ≃ Ψ) (f : Ψ ≃ Ω) :
    (p.renameOpcode e).renameOpcode f = p.renameOpcode (e.trans f) :=
  funext fun i => row_comp (p i) e f

theorem sentence_id (s : OpcodeSentence Φ slots k) :
    s.renameOpcode (Equiv.refl Φ) = s := by
  cases s
  simp only [OpcodeSentence.renameOpcode, profile_id]
  rfl

theorem sentence_comp (s : OpcodeSentence Φ slots k) (e : Φ ≃ Ψ) (f : Ψ ≃ Ω) :
    (s.renameOpcode e).renameOpcode f = s.renameOpcode (e.trans f) := by
  cases s
  simp only [OpcodeSentence.renameOpcode, profile_comp]
  rfl

theorem sentence_sat (inventory : ConfigurationEnumeration (layout slots)) (s : OpcodeSentence Φ slots k)
    (e : Φ ≃ Ψ) (M : CodedModel.{0,v} Ψ Bit) :
    M.Sat (s.renameOpcode e).coded ↔ (reduct e M).Sat s.coded := by
  unfold OpcodeSentence.coded OpcodeSentence.renameOpcode
  rw [CodedModel.sat_le_iff, CodedModel.sat_le_iff]
  exact forall_congr' fun state =>
    Iff.of_eq (congrArg₂ (· ≤ ·) (packed_rename e s.left inventory s.selectLeft M state)
      (packed_rename e s.right inventory s.selectRight M state))

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode
