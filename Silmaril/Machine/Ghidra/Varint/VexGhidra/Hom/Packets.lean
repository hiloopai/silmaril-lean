module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Thms

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Packets

/-! Composition of the broader checked translations at their named entries.
Only successful observations are transported. The extra instruction covers a split return. -/

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom

theorem codecGVG (a : ghidraCodecToVex is = .ok bs)
    (b : vexToGhidraCodecPackets bs = .ok ps) (budget : n + 1 ≤ m)
    (h : Codec.invoke is e l x s n = .ok (v,t)) :
    Codec.invoke (codecPacketsToInstrs ps) e l x s m = .ok (v,t) :=
  codec_vexToGhidra_checked_preserves_ok b e l x s t n m budget v
    ((codec_ghidraToVex_checked_iff a).mpr h)

theorem codecVGV (a : vexToGhidraCodecPackets bs = .ok ps)
    (b : ghidraCodecPacketsToVex ps = .ok cs) (budget : n + 1 ≤ m)
    (h : Vex.invokeCodec bs e l x s n = .ok (v,t)) :
    Vex.invokeCodec cs e l x s m = .ok (v,t) :=
  codec_packetsToVex_checked_preserves_ok b
    (codec_vexToGhidra_checked_preserves_ok a e l x s t n m budget v h)

theorem lengthGVG (a : ghidraLengthToVex is = .ok bs)
    (b : vexToGhidraLengthPackets bs = .ok ps) (budget : n + 1 ≤ m)
    {σ : Type} (s : σ) (x : UInt64) (h : execute is n 0 { rdi := x.toNat } = .ok r) :
    runGhidraLength (lengthPacketsToInstrs ps) m x s = .ok ((r.rax % modulus 4).toUInt64,s) :=
  length_vexToGhidra_checked_preserves_ok b budget
    ((length_ghidraToVex_checked_iff a).mpr ⟨r,h,rfl⟩)

theorem lengthVGV (a : vexToGhidraLengthPackets bs = .ok ps)
    (b : ghidraLengthPacketsToVex ps = .ok cs) (budget : n + 1 ≤ m)
    {σ : Type} {s : σ} (h : Vex.runLength bs n x s = .ok (v,s)) :
    Vex.runLength cs m x s = .ok (v,s) :=
  Proofs.lengthVGV a b budget h

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
