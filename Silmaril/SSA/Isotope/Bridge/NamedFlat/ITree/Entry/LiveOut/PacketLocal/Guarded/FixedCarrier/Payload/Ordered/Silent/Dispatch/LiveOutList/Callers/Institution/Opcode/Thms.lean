module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Thms

import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Institution
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Readback

/-! # Satisfaction under checked opcode rebinding of admitted dispatchers -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Isotope.LambdaSSA (FiniteCFG)
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier (Runtime)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes encodeValue)
open Identity (layout)
open Syntax (Payload Primitives)

attribute [local instance] requestTypes

universe v


/-- The renamed compiler signature assigns the original endpoint types
and effect to the image of each opcode. -/
theorem renameSignature_agrees {κ : Type 1} {Ψ : Type} (P : FlatInstitution.Signature.{0,0} κ)
    (e : P.Instr ≃ Ψ) (f : P.Instr) :
    (renameSignature P e).hasTy.src (e f) = P.hasTy.src f ∧
      (renameSignature P e).hasTy.trg (e f) = P.hasTy.trg f ∧
      (renameSignature P e).hasEff.eff (e f) = P.hasEff.eff f := by
  change P.hasTy.src (e.symm (e f)) = _ ∧ P.hasTy.trg (e.symm (e f)) = _ ∧ P.hasEff.eff (e.symm (e f)) = _
  rw [e.symm_apply_apply]
  exact ⟨rfl, rfl, rfl⟩

/-- The translated profile is the original compiled table with only
its primitive occurrences relabelled. -/
theorem Profile.expected_renameOpcode {Φ Ψ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}
    (p : Profile slots lit k) (e : Φ ≃ Ψ) :
    (p.renameOpcode e).expected = p.expected.mapInstr e :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.expected_rename e p

/-- The inverse opcode rebind recovers the original coded model. -/
theorem reduct_inverse {Φ Ψ : Type} (e : Φ ≃ Ψ) (M : CodedModel.{0,v} Φ Bit) :
    reduct e (reduct e.symm M) = M :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.reduct_inverse
    e M

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P Q : FlatInstitution.Signature.{0,0} κ} {slots : List Bool} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K} {registers : List V}
  {left right : CFG V K P.Instr} {lit : P.Instr → Option Bool}
  (e : P.Instr ≃ Q.Instr) (configs : ConfigurationEnumeration (layout slots))
  (l : Checked (P := P) (seed := seed) (names := names) registers left lit)
  (r : Checked (P := P) (seed := seed) (names := names) registers right lit)
  (l' : l.OpcodeRebinding (Q := Q) e) (r' : r.OpcodeRebinding (Q := Q) e)
  (sel sel' : Tag → Bool)

include configs in
/-- The translated decorated packed endpoint agrees with the original endpoint in the handler reduct. -/
theorem observe_codedEntry_rebindOpcode (M : CodedModel.{0,v} Q.Instr Bit) (s : M.store) :
    let newEntry := l'.val.profile.codedEntry sel
    let oldEntry := l.profile.codedEntry sel
    LambdaSSA.UB.Overlay.denote newEntry.region (M.atEntry newEntry) s =
      LambdaSSA.UB.Overlay.denote oldEntry.region ((reduct e M).atEntry oldEntry) s :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.entry_rename
    e configs l l' sel M s

include l l' configs in
/-- At the agreeing seed, the original and relabelled named runners have the same complete observation. -/
theorem observeNamed_rebindOpcode (M : CodedModel.{0,v} Q.Instr Bit) (s : M.store)
    (store : V → Value Runtime) (agrees : store seed = encodeValue ULift.up M.caller.val) :
    observeNamed (left.mapOp e) names registers store (lit ∘ e.symm) M.handler s sel =
      observeNamed left names registers store lit (reduct e M).handler s sel :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.named_rename
    e configs l l' sel M s store agrees

include configs in
/-- The existing refinement sentence satisfies the two-endpoint opcode reduct square. -/
theorem refinementSentence_rebindOpcode_iff (M : CodedModel.{0,v} Q.Instr Bit) :
    M.Sat (refinementSentence l'.val r'.val sel sel') ↔
      (reduct e M).Sat (refinementSentence l r sel sel') :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.sat_rename
    e configs l r l' r' sel sel' M

variable [DecidableEq P.Instr] (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (stores stores' : CallerStores V)

local notation "cutoff" => callersCutoff l r configs replies sel sel'

/-- Rebind a separating caller and handler on the original cutoff. -/
theorem compareCallers_rebound_countermodel
    (bad : compareCallers? (some l) (some r) configs replies stores stores' sel sel' = some false) :
    ∃ (c : Payload Bit) (handler : Primitives P.Instr cutoff),
      let M := reduct e.symm (CodedModel.mk (Fin cutoff) c handler)
      ¬ M.Sat (refinementSentence l'.val r'.val sel sel') :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.countermodel_rename
    e configs l r l' r' sel sel' replies stores stores' bad

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
