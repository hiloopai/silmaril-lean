module

public import Silmaril.Machine.BPF.ISA.Defs
import Silmaril.Proofs.Machine.BPF.ISA.Wire
import Silmaril.Proofs.Machine.BPF.ISA.Classic
import Silmaril.Proofs.Machine.BPF.ISA.Extended
import Silmaril.Proofs.Machine.BPF.ISA.Streams
import Silmaril.Proofs.Machine.BPF.ISA.Features

/-! Lossless raw layout, strict instruction and stream inverses, and external
identifier substitution. No semantic validity or kernel acceptance is assumed. -/

public section
namespace Silmaril.Machine.BPF.ISA

theorem Wire.read_write (xs : List Slot) : Wire.read (Wire.write xs) = some xs :=
  Proofs.Machine.BPF.ISA.read_write xs

theorem Wire.write_read {ss : List Slot} (xs : List Byte) (h : Wire.read xs = some ss) : Wire.write ss = xs :=
  Proofs.Machine.BPF.ISA.write_read xs h

namespace Classic

theorem Raw.unpack_pack (e : Endian) (r : Raw) : Raw.unpack e (r.pack e) = r :=
  Proofs.Machine.BPF.ISA.classic_unpack_pack e r

theorem Raw.pack_unpack (e : Endian) (s : Slot) : (Raw.unpack e s).pack e = s :=
  Proofs.Machine.BPF.ISA.classic_pack_unpack e s

theorem decodeLoose_encode (i : Insn) : decodeLoose (encode i) = some i :=
  Proofs.Machine.BPF.ISA.Classic.loose_encode i

theorem decode_iff (r : Raw) (i : Insn) : decode r = some i ↔ encode i = r :=
  Proofs.Machine.BPF.ISA.Classic.decode_iff r i

theorem fromBytes_iff (e : Endian) (bs : List Byte) (is : List Insn) :
    fromBytes e bs = some is ↔ toBytes e is = bs :=
  Proofs.Machine.BPF.ISA.Classic.bytes_iff e bs is

end Classic

namespace Extended

theorem Raw.unpack_pack (e : Endian) (r : Raw) : Raw.unpack e (r.pack e) = r :=
  Proofs.Machine.BPF.ISA.extended_unpack_pack e r

theorem Raw.pack_unpack (e : Endian) (s : Slot) : (Raw.unpack e s).pack e = s :=
  Proofs.Machine.BPF.ISA.extended_pack_unpack e s

theorem encode_length (i : Concrete) : (encode i).length = i.slots :=
  Proofs.Machine.BPF.ISA.Extended.encode_length i

theorem decode_iff (p : Profile) (f : Features) (rs : List Raw) (i : Concrete) :
    decode p f rs = some i ↔ wellFormed p f i ∧ encode i = rs :=
  Proofs.Machine.BPF.ISA.Extended.decode_iff p f rs i

theorem decodeProgram_iff (p : Profile) (f : Features) (rs : List Raw) (is : List Concrete) :
    decodeProgram p f rs = some is ↔ is.all (wellFormed p f) ∧ encodeProgram is = rs :=
  Proofs.Machine.BPF.ISA.Extended.program_iff p f rs is

theorem fromBytes_iff (e : Endian) (p : Profile) (f : Features) (bs : List Byte) (is : List Concrete) :
    fromBytes e p f bs = some is ↔ is.all (wellFormed p f) ∧ toBytes e is = bs :=
  Proofs.Machine.BPF.ISA.Extended.bytes_iff e p f bs is

variable {H H' K K' H'' K'' : Type}

theorem Insn.map_id (i : Insn H K) : i.map id id = i := by
  cases i <;> rfl

theorem Insn.map_map (h : H → H') (k : K → K') (h' : H' → H'') (k' : K' → K'') (i : Insn H K) :
    (i.map h k).map h' k' = i.map (h' ∘ h) (k' ∘ k) := by
  cases i <;> rfl

theorem Insn.slots_map (h : H → H') (k : K → K') (i : Insn H K) :
    (i.map h k).slots = i.slots := by
  cases i with
  | core c => cases c <;> rfl
  | _ => rfl

theorem encode_map (h : H → Imm) (k : K → KfuncId) (i : Insn H K) :
    encode (i.map h k) = encodeWith h k i := by
  cases i <;> rfl

theorem encodeProgram_map (h : H → Imm) (k : K → KfuncId) (is : List (Insn H K)) :
    encodeProgram (is.map (Insn.map h k)) = is.flatMap (encodeWith h k) := by
  simp [encodeProgram, List.flatMap_map, encode_map]

theorem Insn.enabled_map (f : Features) (h : H → H') (k : K → K') (i : Insn H K) :
    (i.map h k).enabled f = i.enabled f := by
  cases i <;> rfl

theorem Insn.disable_map (h : H → H') (k : K → K') (i : Insn H K) :
    (i.map h k).disable = i.disable := by
  cases i <;> rfl

theorem Insn.disable_iff (i : Insn H K) (j : FeatureFree) :
    i.disable = some j ↔ i = .core j.val :=
  Proofs.Machine.BPF.ISA.Extended.disable_iff i j

theorem Insn.enabled_disabled (i : Insn H K) :
    i.enabled .disabled ↔ ∃ j, i.disable = some j :=
  Proofs.Machine.BPF.ISA.Extended.enabled_disabled i

theorem encodeWith_disabled (h : H → Imm) (k : K → KfuncId) (i : Insn H K)
    (j : FeatureFree) (ok : i.disable = some j) : encodeWith h k i = j.val.encode := by
  rw [(Insn.disable_iff ..).mp ok]
  rfl

theorem decode_disabled (p : Profile) (f : Features) (rs : List Raw) (i : Concrete) :
    decode p .disabled rs = some i ↔ decode p f rs = some i ∧ ∃ j, i.disable = some j :=
  Proofs.Machine.BPF.ISA.Extended.decode_disabled p f rs i

end Extended
end Silmaril.Machine.BPF.ISA
