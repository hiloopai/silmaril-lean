module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Defs

import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Elgot.ITree (ret vis diverge)
open LambdaSSA (Flat FiniteCFG)
open LambdaSSA.Semantics.Interaction (Transfer)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet unpack)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration Head)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit numberedInterface requestTypes encodeValue)
open Identity (layout observeNamedNumbered)
open LiveBit (rawWithLiterals)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.Syntax (Payload StatePrimitives)

attribute [local instance] requestTypes

universe v
variable {Φ : Type} {slots : List Bool}
  (p : Profile Φ slots) (caller : Payload Bit)

section Machine
variable {A : Syntax.Ty} (m : Machine Φ slots A)

/-- A successful scan retains the exact typed configuration that exposes the head. -/
theorem Machine.scan_path {fuel : Nat} {q origin : Packet (layout slots)}
    {head : Head (Recognize.signature Φ) (layout slots)}
    (found : m.scan caller fuel q = some (origin, head)) :
    Relation.ReflTransGen (fun a b => (m.control (fun _ => false)).step caller a = .inl b) q origin ∧
      (m.control (fun _ => false)).step caller origin = .inr head :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.scan_path
    m caller found

/-- Erasing the productive origin gives the existing control-table scan. -/
theorem Machine.scan_head (fuel : Nat) (q : Packet (layout slots)) :
    (m.scan caller fuel q).map Prod.snd = (m.control (fun _ => false)).scan caller fuel q :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.scan_head
    m caller fuel q

/-- Expose the first request, ordered return or divergence after traversing
silent edges between full typed configurations. -/
theorem Machine.tree_root (configs : ConfigurationEnumeration (layout slots)) (q : Packet (layout slots)) :
    m.tree configs caller q =
      match m.scan caller configs.configs.length q with
      | none => diverge
      | some (origin, .exit tag _) => ret (packedReturn (m.returnPacket caller origin tag))
      | some (_, .diverge) => diverge
      | some (_, .request f arg next) =>
        vis (.call f arg) (fun r => m.tree configs caller (next r.1 r.2)) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.tree_root caller m configs q

/-- Run at the normalized head with the original handler state and the
returning configuration's ordered fields. -/
theorem Machine.observe_step (configs : ConfigurationEnumeration (layout slots)) (q : Packet (layout slots))
    {σ : Type v} (prim : StatePrimitives Φ σ) (s : σ) (selected : Tag → Bool) :
    m.observeAt configs caller q prim s selected =
      match m.scan caller configs.configs.length q with
      | none => WithTop.some {Outcome.diverge}
      | some (origin, .exit tag _) =>
        if selected tag then ⊤ else WithTop.some {Outcome.ret tag (m.returnPacket caller origin tag).2.val s}
      | some (_, .diverge) => WithTop.some {Outcome.diverge}
      | some (_, .request f arg next) =>
        match prim f arg s with
        | .ret a t => let r := unpack a; m.observeAt configs caller (next r.1 r.2) prim t selected
        | .fault t => WithTop.some {Outcome.fault t}
        | .diverge => WithTop.some {Outcome.diverge} :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.observe_step caller m configs q prim s selected

end Machine

/-- Expose the first request, ordered return or divergence after traversing
silent edges between full typed configurations. -/
theorem Profile.tree_root (configs : ConfigurationEnumeration (layout slots)) (q : Packet (layout slots)) :
    p.tree configs caller q =
      match p.scan caller configs.configs.length q with
      | none => diverge
      | some (origin, .exit tag _) => ret (packedReturn (p.returnPacket caller origin tag))
      | some (_, .diverge) => diverge
      | some (_, .request f arg next) =>
        vis (.call f arg) (fun r => p.tree configs caller (next r.1 r.2)) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.tree_root caller p.machine configs q

/-- Run at the normalized head with the original handler state and the
returning configuration's ordered fields. -/
theorem Profile.observe_step (configs : ConfigurationEnumeration (layout slots)) (q : Packet (layout slots))
    {σ : Type v} (prim : StatePrimitives Φ σ) (s : σ) (selected : Tag → Bool) :
    p.observeAt configs caller q prim s selected =
      match p.scan caller configs.configs.length q with
      | none => WithTop.some {Outcome.diverge}
      | some (origin, .exit tag _) =>
        if selected tag then ⊤ else WithTop.some {Outcome.ret tag (p.returnPacket caller origin tag).2.val s}
      | some (_, .diverge) => WithTop.some {Outcome.diverge}
      | some (_, .request f arg next) =>
        match prim f arg s with
        | .ret a t => let r := unpack a; p.observeAt configs caller (next r.1 r.2) prim t selected
        | .fault t => WithTop.some {Outcome.fault t}
        | .diverge => WithTop.some {Outcome.diverge} :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.observe_step caller p.machine configs q prim s selected

theorem case_replay {K : Type 1} {A : Syntax.Ty} (m : Machine Φ slots A) (caller : Payload Bit)
    (names : Fin ((layout slots).length + 2) ≃ K) (literals : Φ → Option Bool) (i : Fin (layout slots).length)
    (typed : (layout slots).get i = Bit) (opcode : Φ) (literal : Bool) (left right : Arm (layout slots))
    (agrees : literals opcode = some literal)
    (rowEq : m.row i = (Row.bitCase typed opcode literal left right : Row Φ (layout slots) _).control) :
    m.RowReplay caller names literals i (Row.bitCase typed opcode literal left right).code :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.case_replay m caller names literals i typed opcode literal left right agrees rowEq

theorem transfer_replay {κ K : Type 1} {P : FlatInstitution.Signature.{0, 0} κ} {A : Syntax.Ty}
    (m : Machine P.Instr slots A) (caller : Payload Bit)
    (names : Fin ((layout slots).length + 2) ≃ K) (literals : P.Instr → Option Bool)
    (i : Fin (layout slots).length) (row : Row P.Instr (layout slots) ((layout slots).get i))
    (supported : row.IsTransfer) (agrees : row.Agrees literals) (rowEq : m.row i = row.control) :
    m.RowReplay caller names literals i row.code :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.transfer_replay
    m caller names literals i row supported agrees rowEq

section Readback

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K} {source : CFG V K P.Instr}
  {literals : P.Instr → Option Bool} {fields : K → List (V × Silmaril.Ty κ)}
  {A : Syntax.Ty} (m : Machine P.Instr slots A)
  (admitted : Admission P (numberedInterface seed names) fields source)
  (codes : Fin (layout slots).length → Flat P.Instr ((layout slots).length + 2) 2)
  (readback : Recognize.NumberedReadback admitted ⟨.br 0 (.pair (.bv 0) .unit), codes⟩)
  (input : V → Value Runtime) (entry : Payload Bit)

local notation "instr" => rawWithLiterals literals
local notation "I" => numberedInterface (κ := κ) seed names
local notation "store" => fun (r : V × Nat) => input (Prod.fst r)
local notation "out" => fun q => FiniteCFG.packedTreeOutput (treeExitNumber (Interface.exits (I)) q)

include readback in
theorem named_tree_of_readback (configs : ConfigurationEnumeration (layout slots))
    (seedValue : input seed = encodeValue ULift.up entry.val)
    (rows : ∀ i, m.RowReplay entry names literals i (codes i)) :
    LiveOut.observeRaw instr (I).exits (fun k => (fields k).map Prod.fst) source input =
      m.tree configs entry ⟨0, entry⟩ :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.named_tree_of_readback m admitted codes readback input entry configs seedValue rows

end Readback

section Named

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {seed first second : V} {names : Fin ((layout slots).length + 2) ≃ K} {source : CFG V K P.Instr}
  {literals : P.Instr → Option Bool}
  (ck : PacketDispatch.Checked (P := P) (slots := slots) (seed := seed) (first := first) (second := second)
    (names := names) source literals)
  (input : V → Value Runtime) (entry : Payload Bit)

local notation "instr" => rawWithLiterals literals
local notation "I" => numberedInterface (κ := κ) seed names

/-- Exact compiler readback relates the complete original weak tree to
typed normalization, including a packet changed on a silent transfer. -/
theorem Checked.named_tree (configs : ConfigurationEnumeration (layout slots))
    (seedValue : input seed = encodeValue ULift.up entry.val) :
    LiveOut.observeRaw instr (I).exits (fun _ => [first, second]) source input =
      ck.profile.tree configs entry ⟨0, entry⟩ :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.named_tree ck input entry configs seedValue

/-- Caller agreement connects the actual named observer to the typed normalized
observer, with the same ordered exits, live-out fields and deterministic handler. -/
theorem Checked.observe_normalized (configs : ConfigurationEnumeration (layout slots))
    (seedValue : input seed = encodeValue ULift.up entry.val)
    {σ : Type v} (prim : StatePrimitives P.Instr σ) (s : σ) (selected : Tag → Bool) :
    observeNamedNumbered source names first second input literals prim s selected =
      ck.profile.observeAt configs entry ⟨0, entry⟩ prim s selected := by
  unfold observeNamedNumbered Profile.observeAt Machine.observeAt
  rw [ck.named_tree input entry configs seedValue]

end Named

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
