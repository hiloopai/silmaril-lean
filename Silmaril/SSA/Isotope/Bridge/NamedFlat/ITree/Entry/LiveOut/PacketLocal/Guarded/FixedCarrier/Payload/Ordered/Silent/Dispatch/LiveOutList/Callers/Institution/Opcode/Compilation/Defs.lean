module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.InstructionMap.Defs

/-! # Compile literal opcode renames from the original exact admission -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open CategoryTheory
open Recognize (numberedInterface NumberedReadback)
open Identity (layout)

/-- A type- and effect-preserving map into the transported compiler
signature. The types of all arguments and results remain fixed. -/
def renameSignatureHom {κ : Type 1} {Ψ : Type} (P : FlatInstitution.Signature.{0,0} κ) (e : P.Instr ≃ Ψ) :
    P ⟶ renameSignature P e :=
  ⟨⟨e, id, id, fun f => (renameSignature_agrees P e f).1, fun f => (renameSignature_agrees P e f).2.1,
    fun f => (renameSignature_agrees P e f).2.2⟩, rfl, rfl⟩

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K] {P : FlatInstitution.Signature.{0,0} κ} {Ψ : Type}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source : CFG V K P.Instr} {lit : P.Instr → Option Bool}

/-- Reuse the source admission to compile the literal RTL rename. The
translated numbered rows and original ordered selectors are certified
against the actual packet-local versioner and lexical elaborator. -/
def Checked.compileRenameOpcode
    (ck : Checked (P := P) (seed := seed) (names := names) registers source lit) (e : P.Instr ≃ Ψ) :
    ck.OpcodeRebinding (Q := renameSignature P e) e :=
  let a := ck.admitted.mapOp (renameSignatureHom P e)
  let profile := ck.profile.renameOpcode e
  have count : a.versioned.source.blocks.length = (layout slots).length := by
    simpa only [a, Admission.mapOp, SSA.map, CFG.mapOp, List.length_map] using ck.readback.count
  let readback : NumberedReadback a profile.expected :=
    ⟨count, by
      change elaborateAt (ck.admitted.versioned.source.mapOp e)
        (numberedInterface (κ := κ) seed names).exits (numberedInterface (κ := κ) seed names).version.names
        _ count = _
      rw [elaborateAt_mapOp e _ _ _ _ ck.readback.count count, ck.readback.accepted]
      exact congrArg some (ck.profile.expected_renameOpcode e).symm,
      fun i => (labelIndex_mapOp e ck.admitted.versioned.source _ (names i)).trans (ck.readback.numbered i)⟩
  ⟨⟨a, profile, readback⟩, rfl⟩

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
