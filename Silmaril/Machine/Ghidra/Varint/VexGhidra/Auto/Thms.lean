module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.IRSBThms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Integration

/-! Composition at the proved execution profiles. -/

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Auto

theorem normalizedLinear {src dst} (ok : Normalize.normalize src = some dst)
    (safe : Normalize.checkRounds src.length src) (m : Vex.Mode) (l : Codec.Layout)
    (pc : Nat) (g : Vex.Guest) (s : Codec.State) (o : Hom.Exit Vex.Fault Vex.Guest)
    (active : o ≠ .error .exhausted) :
    (∃ n, Vex.execute m src l n pc g s = o) ↔
    (∃ k, AutoVP.execute m (dst.map AutoVP.lower) l k pc g s = o) := by
  simp only [AutoVP.program_correct]
  exact Normalize.checked_result_iff m l ok safe pc g s o active

theorem graphProfiles {ctx fuel graph src out dst is}
    (ok : Graph.Projection.certify ctx fuel graph src = some (out,dst))
    (tr : Hom.toCodec dst = some is ∨ Hom.toVex is = some dst)
    (l : Codec.Layout) (pc : Nat) (g : Vex.Guest) (s : Codec.State)
    (o : Hom.Exit Codec.Fault Codec.Regs) :
    (∃ n, Hom.observe Hom.regs (AutoVP.execute .withMemory (src.map AutoVP.lower) l n pc g s) = o) ↔
    (∃ k, AutoPV.IRSB.execute (is.map AutoPV.IRSB.translate) l k pc (Hom.regs g) s = o) := by
  simp only [AutoVP.program_correct, AutoPV.IRSB.program]
  exact Hom.graphCodec ok tr l pc g s o

theorem normalizedPCode {src dst} (ok : Normalize.normalize src = some dst)
    (safe : Normalize.checkRounds src.length src) (m : Vex.Mode) (l : Codec.Layout)
    (pc : Nat) (g : Vex.Guest) (s : Codec.State) (o : Hom.Exit Vex.Fault Vex.Guest)
    (active : o ≠ .error .exhausted) :
    (∃ n, Vex.execute m src l n pc g s = o) ↔
    (∃ k, AutoVP.PCode.execute (AutoVP.PCode.program m dst) l k pc g s = o) := by
  simp only [AutoVP.pcode_correct]
  exact Normalize.checked_result_iff m l ok safe pc g s o active

theorem graphPCode {ctx fuel graph src out dst is}
    (ok : Graph.Projection.certify ctx fuel graph src = some (out,dst))
    (tr : Hom.toCodec dst = some is ∨ Hom.toVex is = some dst)
    (l : Codec.Layout) (pc : Nat) (g : Vex.Guest) (s : Codec.State)
    (o : Hom.Exit Codec.Fault Codec.Regs) :
    (∃ n, Hom.observe Hom.regs (AutoVP.PCode.execute (AutoVP.PCode.program .withMemory src) l n pc g s) = o) ↔
    (∃ k, AutoPV.IRSB.execute (is.map AutoPV.IRSB.translate) l k pc (Hom.regs g) s = o) := by
  simp only [AutoVP.pcode_correct, AutoPV.IRSB.program]
  exact Hom.graphCodec ok tr l pc g s o

/-- Call splitting needs its local certificate. Flat compilation needs no decoder admission. -/
theorem normalizedCalls {src dst l} (ok : NormalizeCalls.normalize src = some dst)
    (safe : NormalizeCalls.Certified l src.length src) (s : Calls.Machine)
    (o : Except Calls.Error Calls.Machine) (active : o ≠ .error (.vex .exhausted)) :
    (∃ n, AutoCalls.execute l (AutoCalls.toPCode src) n s = o) ↔
    (∃ k, AutoCalls.Graph.execute l (AutoCalls.Graph.roundTrip dst) k s = o) := by
  rw [AutoCalls.execute_correct, AutoCalls.roundTrip_correct]
  exact NormalizeCalls.result_iff ok safe s o active

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Auto
