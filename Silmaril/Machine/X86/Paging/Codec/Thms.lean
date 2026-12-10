module

public import Silmaril.Machine.X86.Paging.Codec.Defs
import Silmaril.Proofs.Machine.X86.Paging.Codec.Basic

public section

namespace Silmaril.Machine.X86.Paging.Codec

theorem base_aligned (s : Size) (w : BitVec 64) : base s w % s.bytes = 0 :=
  Nat.mul_mod_left _ _

theorem base_fits_iff (p : Profile) (s : Size) (w : BitVec 64) :
    base s w + s.bytes ≤ 2 ^ p.maxPhyAddr ↔ w.toNat % 2 ^ 52 < 2 ^ p.maxPhyAddr :=
  Proofs.Machine.X86.Paging.Codec.base_fits_iff p s w

theorem decode_ok_iff (p : Profile) (n : Nat) (w : BitVec 64) (e : Entry p n) :
    decode p n w = .ok e ↔ Encodes p n w e :=
  Proofs.Machine.X86.Paging.Codec.decode_ok_iff p n w e

theorem decode_nonpresent (p : Profile) (n : Nat) (w : BitVec 64)
    (h : w.getLsbD 0 = false) : decode p n w = .ok .absent :=
  (decode_ok_iff ..).mpr (.inl ⟨h, rfl⟩)

end Silmaril.Machine.X86.Paging.Codec
