module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Thms

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs

theorem lengthVGV (a : vexToGhidraLengthPackets bs = .ok ps)
    (b : ghidraLengthPacketsToVex ps = .ok cs) (budget : n + 1 ≤ m)
    {σ : Type} {s : σ} (h : Vex.runLength bs n x s = .ok (v,s)) :
    Vex.runLength cs m x s = .ok (v,s) := by
  have mid := length_vexToGhidra_checked_preserves_ok a budget h
  unfold runGhidraLength at mid
  cases he : execute (lengthPacketsToInstrs ps) m 0 { rdi := x.toNat } <;> rw [he] at mid
  · contradiction
  · exact (length_packetsToVex_checked_preserves_ok b (caller := s) he).trans
      (congrArg Except.ok (Except.ok.inj mid))

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
