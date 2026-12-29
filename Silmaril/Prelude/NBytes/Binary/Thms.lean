module

public import Silmaril.Prelude.NBytes.Binary.Defs
import Silmaril.Prelude.NBytes.Thms
import Silmaril.Proofs.Prelude.NBytes.Binary

/-! # N-ary ↔ binary byte-sequence conversions: theorems

## `toKBytes` theorems (require `wf = true` only where noted)
* `toKBytes_wf` — the rope is always well-formed.
* `toKBytes_len_eq` — `(toKBytes t).len = t.toList.length` (always).
* `toKBytes_toList_eq` — `(toKBytes t).toList = t.toList.map UInt8.ofNat` (always).
* `toKBytes_byteLen_eq` — `(toKBytes t).len = t.byteLen` (requires `wf = true`).

## `ofKBytes` theorems
* `wf_ofKBytes` — always well-formed.
* `toList_ofKBytes` — `(ofKBytes kb).toList.map UInt8.ofNat = kb.toList` (unconditional).
* `byteLen_ofKBytes_toList` — `(ofKBytes kb).byteLen = kb.toList.length` (unconditional).
* `byteLen_ofKBytes_wf` — `(ofKBytes kb).byteLen = kb.len` (requires `kb.wf = true`).

**Note on malformed KBytes**: `byteLen_ofKBytes_toList` is unconditional.  For a structurally
malformed node such as `KBytes.node 999 (.leaf 1 0) (.leaf 1 0)`, `kb.len = 999` but
`(ofKBytes kb).byteLen = 2 = kb.toList.length`.  `byteLen_ofKBytes_wf` holds only when
`kb.wf = true`, which forces `kb.len = l.len + r.len`.

## `flatByteBranch` theorems (unconditional)
* `wf_flatByteBranch` — always well-formed.
* `toList_flatByteBranch` — `(flatByteBranch bs).toList = bs.map (· % 256)`.
* `byteLen_flatByteBranch` — `(flatByteBranch bs).byteLen = bs.length`.
* `singleByte_toList` — single-byte leaf: `NBytes.toList (NTree.leaf (NBytes.rawPayload 1 b)) = [b % 256]`
  (stated in `Defs`).

## No structural inverse
`ofKBytes (toKBytes t)` is a chain of single-byte leaves and need not equal `t`.
`toKBytes (ofKBytes kb)` is a chain of single-byte leaves, denotationally equivalent.
Only their `toList` denotations (up to `UInt8.ofNat`) agree.
-/

@[expose] public section
namespace Silmaril.NBytes

open Silmaril.Proofs.Prelude.NBytes.Binary

/-! ## `toKBytes` -/

/-- `(toKBytes t).wf = true`: the byte rope is always well-formed. -/
theorem toKBytes_wf (t : NBytes) : (t.toKBytes).wf = true :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toKBytes_wf t

/-- `(toKBytes t).len = t.toList.length`: length is preserved (always). -/
theorem toKBytes_len_eq (t : NBytes) :
    (t.toKBytes).len = t.toList.length :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toKBytes_len_eq t

/-- `(toKBytes t).toList = t.toList.map UInt8.ofNat`: denotation bridge (always). -/
theorem toKBytes_toList_eq (t : NBytes) :
    (t.toKBytes).toList = t.toList.map (fun b => UInt8.ofNat b) :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toKBytes_toList_eq t

/-- For well-formed `t`, `(toKBytes t).len = t.byteLen`. -/
theorem toKBytes_byteLen_eq {t : NBytes} (hwf : t.wf = true) :
    (t.toKBytes).len = t.byteLen := by
  rw [toKBytes_len_eq, NBytes.toList_length hwf]

/-! ## `ofKBytes` -/

/-- `(ofKBytes kb).wf = true`: the mirrored tree is always well-formed. -/
theorem wf_ofKBytes (kb : KBytes) : (NBytes.ofKBytes kb).wf = true :=
  Silmaril.Proofs.Prelude.NBytes.Binary.ofKBytes_wf kb

/-- Unconditional denotation bridge: `(ofKBytes kb).toList.map UInt8.ofNat = kb.toList`.
    Holds even for structurally malformed `kb`. -/
theorem toList_ofKBytes (kb : KBytes) :
    (NBytes.ofKBytes kb).toList.map UInt8.ofNat = kb.toList :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toList_ofKBytes_eq kb

/-- `(ofKBytes kb).byteLen = kb.toList.length` (unconditional).
    For malformed `kb` this may differ from `kb.len`. -/
theorem byteLen_ofKBytes_toList (kb : KBytes) :
    (NBytes.ofKBytes kb).byteLen = kb.toList.length :=
  Silmaril.Proofs.Prelude.NBytes.Binary.ofKBytes_byteLen_toList kb

/-- `(ofKBytes kb).byteLen = kb.len` (requires `kb.wf = true`). -/
theorem byteLen_ofKBytes_wf {kb : KBytes} (hwf : kb.wf = true) :
    (NBytes.ofKBytes kb).byteLen = kb.len :=
  Silmaril.Proofs.Prelude.NBytes.Binary.ofKBytes_byteLen_wf hwf

/-! ## `flatByteBranch` -/

/-- `(flatByteBranch bs).wf = true`. -/
theorem wf_flatByteBranch (bs : List Nat) : (NBytes.flatByteBranch bs).wf = true :=
  Silmaril.Proofs.Prelude.NBytes.Binary.wf_flatByteBranch bs

/-- `(flatByteBranch bs).toList = bs.map (· % 256)`. -/
theorem toList_flatByteBranch (bs : List Nat) :
    (NBytes.flatByteBranch bs).toList = bs.map (· % 256) :=
  Silmaril.Proofs.Prelude.NBytes.Binary.toList_flatByteBranch bs

/-- `(flatByteBranch bs).byteLen = bs.length`. -/
theorem byteLen_flatByteBranch (bs : List Nat) :
    (NBytes.flatByteBranch bs).byteLen = bs.length :=
  Silmaril.Proofs.Prelude.NBytes.Binary.byteLen_flatByteBranch bs

end Silmaril.NBytes
