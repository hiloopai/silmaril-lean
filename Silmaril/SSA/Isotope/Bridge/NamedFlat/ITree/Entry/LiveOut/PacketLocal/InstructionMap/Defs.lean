module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Version.InstructionMap.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.LiveOut.InstructionMap.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Thms
public import Silmaril.SSA.LambdaRTL.Thms

/-! # Map an exact packet-local admission through literal opcode relabelling -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal

open CategoryTheory
open Silmaril.SSA.LambdaRTL
open Silmaril.SSA.LambdaRTL.CFG.Cyclic
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u v

variable {κ V K : Type (u + 1)} [DecidableEq V] [DecidableEq K]
  {P Q : FlatInstitution.Signature.{u,v} κ} {I : Interface κ V K}
  {fields : K → List (V × Ty κ)} {source : CFG V K P.Instr}

/-- Transport closure and the lexical certificate for the actual
empty-record versioner, with the original live-out selectors and interface. -/
def Admission.mapOp (a : Admission P I fields source) (g : P ⟶ Q) :
    Admission Q I fields (source.mapOp g.toSignatureMap.instr) := by
  let opcode := g.toSignatureMap.instr
  let selectors := fun k => (fields k).map Prod.fst
  have attached := CFG.Cyclic.LiveOut.attach_mapOp opcode selectors source
  refine ⟨?_, a.versioned.map g, ?_⟩
  · rw [attached]
    intro item mem
    obtain ⟨old, belongs, rfl⟩ := List.mem_map.mp mem
    simpa only [CFG.Block.mapOp, CFG.Body.toRegion_mapOp, Region.fv_mapOp] using a.closed old belongs
  · change a.versioned.source.mapOp opcode = Versioning.compilePacketLocal _
    rw [attached, Versioning.compilePacketLocal_mapOp, a.compiled]

end Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal
