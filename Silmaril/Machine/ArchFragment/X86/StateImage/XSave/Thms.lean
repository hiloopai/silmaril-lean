module

public import Silmaril.Machine.ArchFragment.X86.StateImage.XSave.Linux
public import Silmaril.Machine.ArchFragment.X86.StateImage.Thms
import Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.XSave.Codec

public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.XSave

theorem round64_spec (n : Nat) :
    n ≤ round64 n ∧ round64 n < n + 64 ∧ round64 n % 64 = 0 := by
  unfold round64
  omega

theorem absent {p : Profile} (s : Snapshot p) (id size : Nat) (h : s.present id = false) :
    s.component? id size = none := by
  simp [Snapshot.component?, h]

theorem inspect_encode {p : Profile} (s : Snapshot p) :
    inspect? p s.raw.encode = some s :=
  Proofs.Machine.ArchFragment.X86.StateImage.XSave.inspect_encode s

theorem encode_inspect {p : Profile} {bs : List UInt8} {s : Snapshot p}
    (h : inspect? p bs = some s) : s.raw.encode = bs :=
  Proofs.Machine.ArchFragment.X86.StateImage.XSave.encode_inspect h

end Silmaril.Machine.ArchFragment.X86.StateImage.XSave
