module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition.Defs
public import Silmaril.Logic.Institution.Morphism
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Composition

/-! # Identity and composition for the checked opcode-translation diagrams -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Logic.Institution (Inst Room)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (ConfigurationEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedModel)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit requestTypes)
open Identity (layout)
open CategoryTheory

attribute [local instance] requestTypes

universe v
variable {Φ Ψ Ω : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}

@[simp] theorem reduct_id (M : CodedModel.{0,v} Φ Bit) : reduct (Equiv.refl Φ) M = M := by
  cases M
  rfl

theorem reduct_comp (e : Φ ≃ Ψ) (f : Ψ ≃ Ω) (M : CodedModel.{0,v} Ω Bit) :
    reduct (e.trans f) M = reduct e (reduct f M) := rfl

@[simp] theorem Profile.renameOpcode_id (p : Profile slots lit k) :
    p.renameOpcode (Equiv.refl Φ) = p :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.profile_id p

theorem Profile.renameOpcode_comp (p : Profile slots lit k) (e : Φ ≃ Ψ) (f : Ψ ≃ Ω) :
    (p.renameOpcode e).renameOpcode f = p.renameOpcode (e.trans f) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.profile_comp p e f

@[simp] theorem OpcodeSentence.renameOpcode_id (s : OpcodeSentence Φ slots k) :
    s.renameOpcode (Equiv.refl Φ) = s :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.sentence_id s

theorem OpcodeSentence.renameOpcode_comp (s : OpcodeSentence Φ slots k) (e : Φ ≃ Ψ) (f : Ψ ≃ Ω) :
    (s.renameOpcode e).renameOpcode f = s.renameOpcode (e.trans f) :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.sentence_comp s e f

theorem OpcodeSentence.sat_renameOpcode (inventory : ConfigurationEnumeration (layout slots)) (s : OpcodeSentence Φ slots k)
    (e : Φ ≃ Ψ) (M : CodedModel.{0,v} Ψ Bit) :
    M.Sat (s.renameOpcode e).coded ↔ (reduct e M).Sat s.coded :=
  Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode.sentence_sat
    inventory s e M

/-- A fixed packet layout and ordered live-out arity give a room over each
opcode alphabet, with the existing directed coded satisfaction. -/
def opcodeRoom (Φ : Type) (slots : List Bool) (k : Nat) : Room.{0,v+1,v+1} where
  Sen := OpcodeSentence Φ slots k
  Mod := Cat.of (Discrete (CodedModel.{0,v} Φ Bit))
  Sat M s := M.as.Sat s.coded

def opcodeCorridor (inventory : ConfigurationEnumeration (layout slots)) (e : Φ ≃ Ψ) :
    opcodeRoom.{v} Φ slots k ⟶ opcodeRoom.{v} Ψ slots k where
  sen s := s.renameOpcode e
  mod := Discrete.functor fun M => Discrete.mk (reduct e M)
  sat M s := s.sat_renameOpcode inventory e M.as

/-- The existing type-isomorphism groupoid acts by dispatcher corridors.
Its objects are opcode alphabets with the fixed constructor-Bit request
and reply types of this profile. -/
def opcodeRooms (inventory : ConfigurationEnumeration (layout slots)) (k : Nat) :
    Reindex.IndexGroupoid.{0} ⥤ Room.{0,v+1,v+1} where
  obj Φ := opcodeRoom Φ.of slots k
  map f := opcodeCorridor inventory f.iso.toEquiv
  map_id Φ := Room.hom_ext (funext OpcodeSentence.renameOpcode_id)
    (CategoryTheory.Functor.ext fun M => congrArg Discrete.mk (reduct_id M.as))
  map_comp f g := Room.hom_ext (funext fun s => (s.renameOpcode_comp f.iso.toEquiv g.iso.toEquiv).symm)
    (CategoryTheory.Functor.ext fun M => congrArg Discrete.mk (reduct_comp f.iso.toEquiv g.iso.toEquiv M.as))

/-- The named compiler maps into the packed sentences of this existing
room-functor institution. Compiler signatures carry their operand, result
and effect assignments separately. -/
def opcodeInstitution (inventory : ConfigurationEnumeration (layout slots)) (k : Nat) :
    Inst.{1,0,0,v+1,v+1} :=
  ⟨Reindex.IndexGroupoid.{0}, opcodeRooms inventory k⟩

section Compiler

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K] {P : FlatInstitution.Signature.{0,0} κ}
  {seed : V} {names : Fin ((layout slots).length + 2) ≃ K} {registers : List V}
  {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}

@[simp] theorem renameSignature_id (P : FlatInstitution.Signature.{0,0} κ) :
    renameSignature P (Equiv.refl P.Instr) = P := by
  cases P
  rfl

theorem renameSignature_comp (P : FlatInstitution.Signature.{0,0} κ) (e : P.Instr ≃ Ψ) (f : Ψ ≃ Ω) :
    renameSignature (renameSignature P e) f = renameSignature P (e.trans f) := rfl

variable (l : Checked (P := P) (seed := seed) (names := names) registers source literals)
  (r : Checked (P := P) (seed := seed) (names := names) registers target literals)
  (leftExit rightExit : Tag → Bool)

local notation "identityOpcode" => Equiv.refl P.Instr

/-- The actual lexical compiler output is preserved by the identity rename. -/
theorem Checked.compileRenameOpcode_versioned_id :
    (l.compileRenameOpcode identityOpcode).val.admitted.versioned.source = l.admitted.versioned.source :=
  CFG.mapOp_id _

/-- The actual lexical compiler output is identical for successive
renames and their composite. -/
theorem Checked.compileRenameOpcode_versioned_comp (e : P.Instr ≃ Ψ) (f : Ψ ≃ Ω) :
    ((l.compileRenameOpcode e).val.compileRenameOpcode f).val.admitted.versioned.source =
      (l.compileRenameOpcode (e.trans f)).val.admitted.versioned.source :=
  (CFG.mapOp_comp e f _).symm

/-- Compiling the literal named rename presents the corridor's translated
sentence at the same ordered interface. -/
theorem OpcodeSentence.ofChecked_renameOpcode (e : P.Instr ≃ Ψ) :
    ofChecked (l.compileRenameOpcode e).val (r.compileRenameOpcode e).val leftExit rightExit =
      (ofChecked l r leftExit rightExit).renameOpcode e := rfl

/-- The literal identity rename yields the original coded refinement sentence. -/
theorem refinementSentence_compileRenameOpcode_id :
    refinementSentence (l.compileRenameOpcode identityOpcode).val (r.compileRenameOpcode identityOpcode).val
      leftExit rightExit = refinementSentence l r leftExit rightExit :=
  congrArg OpcodeSentence.coded ((OpcodeSentence.ofChecked l r leftExit rightExit).renameOpcode_id)

/-- Sequential compilation and the composite rename give the same coded
sentence, including both selected exit continuations. -/
theorem refinementSentence_compileRenameOpcode_comp (e : P.Instr ≃ Ψ) (f : Ψ ≃ Ω) :
    refinementSentence ((l.compileRenameOpcode e).val.compileRenameOpcode f).val
      ((r.compileRenameOpcode e).val.compileRenameOpcode f).val leftExit rightExit =
    refinementSentence (l.compileRenameOpcode (e.trans f)).val (r.compileRenameOpcode (e.trans f)).val
      leftExit rightExit :=
  congrArg OpcodeSentence.coded ((OpcodeSentence.ofChecked l r leftExit rightExit).renameOpcode_comp e f)

/-- The corridor satisfaction condition at the literal compiler outputs. -/
theorem refinementSentence_compileRenameOpcode_sat_iff
    (e : P.Instr ≃ Ψ) (inventory : ConfigurationEnumeration (layout slots)) (M : CodedModel.{0,v} Ψ Bit) :
    M.Sat (refinementSentence (l.compileRenameOpcode e).val (r.compileRenameOpcode e).val leftExit rightExit) ↔
      (reduct e M).Sat (refinementSentence l r leftExit rightExit) :=
  refinementSentence_rebindOpcode_iff (Q := renameSignature P e) e inventory l r
    (l.compileRenameOpcode e) (r.compileRenameOpcode e) leftExit rightExit M

end Compiler

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
