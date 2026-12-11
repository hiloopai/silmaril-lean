module

public import Silmaril.Formats.Compression.Zlib.Bounded.Defs
import Silmaril.Proofs.Formats.Compression.Zlib.Bounded.Core

public section
namespace Silmaril.Formats.Compression.Zlib

/-- Exact whole-member semantics with an inclusive output budget. -/
theorem decompressBounded_iff (budget : Nat) (bytes out : ByteArray) :
    decompressBounded budget bytes = .ok out ↔
      zlibDecompress bytes = some out ∧ out.size ≤ budget :=
  Proofs.Formats.Compression.Zlib.Bounded.decompressBounded_iff budget bytes out

/-- In particular, a valid member one byte over budget gives an explicit limit
error. No validity assumption is needed in the forward direction of the iff. -/
theorem decompressBounded_of_some {bytes out : ByteArray} (budget : Nat)
    (ok : zlibDecompress bytes = some out) :
    decompressBounded budget bytes =
      if out.size > budget then .error .outputLimit else .ok out :=
  Proofs.Formats.Compression.Zlib.Bounded.decompressBounded_of_some budget ok

theorem decompressBounded_mono {lo hi : Nat} {bytes out : ByteArray}
    (h : decompressBounded lo bytes = .ok out) (le : lo ≤ hi) :
    decompressBounded hi bytes = .ok out := by
  obtain ⟨ok, fits⟩ := (decompressBounded_iff ..).mp h
  exact (decompressBounded_iff ..).mpr ⟨ok, Nat.le_trans fits le⟩

namespace Bounded
open Deflate

/-- The stored length alone suffices for refusal, even with no payload. -/
theorem stored_limit {r rest : LSBReader} {budget len : Nat} {out : Array UInt8}
    (header : storedHeader? r = some (len, rest)) (over : out.size + len > budget) :
    body budget 0 r out = .error .outputLimit := by
  simp [body, header, over]

/-- Refusal depends on the parsed token and history size, before emission. -/
theorem token_limit {li di : Array Nat} {lit dist : HuffmanTable} {r rest : LSBReader}
    {token : Token} {budget fuel : Nat} {out : Array UInt8}
    (parsed : readTokenIdx li di lit dist r out.size = .ok (token, rest))
    (over : out.size + growth token > budget) :
    symbols budget li di lit dist (fuel + 1) r out = .error .outputLimit := by
  rw [symbols, parsed]
  simp only [over, ↓reduceIte]

/-- Every history passed to the next block fits, even if that block is malformed. -/
theorem body_fits {budget btype : Nat} {r : LSBReader} {out : Array UInt8} {s : State}
    (h : body budget btype r out = .ok s) : s.1.size ≤ budget :=
  Proofs.Formats.Compression.Zlib.Bounded.body_fits h

/-- Every prefix of a reserved overlap copy fits, including the final push. -/
theorem copy_prefix_fits {budget len n : Nat} (d : Nat) (out : Array UInt8)
    (fits : out.size + len ≤ budget) (hle : n ≤ len) :
    (copyBackArr d out n).size ≤ budget := by
  rw [Proofs.Formats.Compression.Zlib.Bounded.copy_size]
  omega

/-- Even if a later stored byte is missing, each prefix already read fits. -/
theorem stored_prefix_fits {budget len n : Nat} {out : Array UInt8} {r : LSBReader} {s : State}
    (fits : out.size + len ≤ budget) (hle : n ≤ len)
    (read : readStoredBytesArr out r n = .ok s) : s.1.size ≤ budget := by
  rw [Proofs.Formats.Compression.Zlib.Bounded.stored_size _ _ _ read]
  omega

end Bounded
end Silmaril.Formats.Compression.Zlib
