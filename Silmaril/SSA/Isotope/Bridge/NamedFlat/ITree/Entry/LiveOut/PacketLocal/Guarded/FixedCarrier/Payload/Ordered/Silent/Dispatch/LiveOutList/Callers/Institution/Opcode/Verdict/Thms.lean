module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Thms

import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Verdict

/-! # Whole-input verdict invariance under checked opcode rebinding -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)

attribute [local instance] requestTypes

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P Q : FlatInstitution.Signature.{0,0} κ} {slots : List Bool} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K} {registers : List V}
  {left right : CFG V K P.Instr} {lit : P.Instr → Option Bool}

variable [DecidableEq P.Instr] [DecidableEq Q.Instr]
  (e : P.Instr ≃ Q.Instr)
  (l : Checked (P := P) (seed := seed) (names := names) registers left lit)
  (r : Checked (P := P) (seed := seed) (names := names) registers right lit)
  (l' : l.OpcodeRebinding (Q := Q) e) (r' : r.OpcodeRebinding (Q := Q) e)
  (configs configs' : ConfigurationEnumeration (layout slots))
  (replies : ReplyEnumeration (Recognize.signature P.Instr)) (replies' : ReplyEnumeration (Recognize.signature Q.Instr))
  (stores stores' renamedStores renamedStores' : CallerStores V) (sel sel' : Tag → Bool)

local notation "oldVerdict" => compareCallers? (some l) (some r) configs replies stores stores' sel sel'
local notation "newVerdict" =>
  compareCallers? (some l'.val) (some r'.val) configs' replies' renamedStores renamedStores' sel sel'
local notation "oldSeeds" => (seedsMatch seed stores && seedsMatch seed stores')
local notation "newSeeds" => (seedsMatch seed renamedStores && seedsMatch seed renamedStores')

/-- For paired exact admissions, the executable verdicts coincide precisely
when the aggregate caller-seed checks agree. Valid seeds give the same
acceptance or rejection. Failed seed checks on both sides give unknown. -/
theorem compareCallers_rebindOpcode_eq_iff : oldVerdict = newVerdict ↔ oldSeeds = newSeeds :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.verdict_eq_iff
    e l r l' r' configs configs' replies replies' stores stores' renamedStores renamedStores' sel sel'

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
