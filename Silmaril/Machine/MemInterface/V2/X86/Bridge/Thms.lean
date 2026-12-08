module

public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.X86.Bridge.Handler

/-!
# V2 × x86-TSO per-command bridge: theorems

PROVED (standard axioms only; proofs in
`Silmaril.Proofs.Machine.MemInterface.V2.X86.Bridge.Handler`):

**Conversion roundtrips**
- `uInt8ToByte_byteToUInt8`: `uInt8ToByte ∘ byteToUInt8 = id`
- `byteToUInt8_uInt8ToByte`: `byteToUInt8 ∘ uInt8ToByte = id`
- `readResultToBytes_length`: `(readResultToBytes n r).length = n`
- `dataToBytes_length`: `(dataToBytes n data).length = n`
- `readResult_roundtrip`: `bytesToReadResult (readResultToBytes n r) _ = r`

**SC handler**
- `scHandler_read_ok`: ordinary successful read iff.
- `scHandler_read_abort`: ordinary read with memory hole iff.
- `scHandler_write`: ordinary write iff.
- `scHandler_mfence`: MFENCE iff `m' = m`.

**x86-TSO handler**
- `xTsoHandler_read_ok`: ordinary successful read iff.
- `xTsoHandler_read_abort`: ordinary read with memory hole iff.
- `xTsoHandler_write`: ordinary write iff.
- `xTsoHandler_mfence`: MFENCE iff `XWeakStep s (.fence t) s'`.

**SC → x86-TSO embedding**
- `sc_to_tso_handler`: any SC handler step embeds into a TSO handler step from the
  `xembed`-lifted state.  Together with `sb_mfence_forbidden`, this sharpens the contrast
  between SC and TSO at the per-command level.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.X86.Bridge

open Silmaril.X86.MemoryModel.Tso
open Silmaril.Machine.MemInterface.V2.X86

/-! ## Conversion roundtrips -/

@[simp]
theorem uInt8ToByte_byteToUInt8 (b : Byte) : uInt8ToByte (byteToUInt8 b) = b :=
  Proofs.uInt8ToByte_byteToUInt8 b

@[simp]
theorem byteToUInt8_uInt8ToByte (u : UInt8) : byteToUInt8 (uInt8ToByte u) = u :=
  Proofs.byteToUInt8_uInt8ToByte u

theorem readResultToBytes_length (n : Nat) (r : V2.ReadResult n 0) :
    (readResultToBytes n r).length = n :=
  Proofs.readResultToBytes_length n r

theorem dataToBytes_length (n : Nat) (data : Fin n → UInt8) :
    (dataToBytes n data).length = n :=
  Proofs.dataToBytes_length n data

/-- `bytesToReadResult` and `readResultToBytes` are mutually inverse at `nt = 0`. -/
theorem readResult_roundtrip (n : Nat) (r : V2.ReadResult n 0) :
    bytesToReadResult (readResultToBytes n r) (readResultToBytes_length n r) = r :=
  Proofs.readResult_roundtrip n r

/-! ## SC handler unfoldings -/

/-- An ordinary SC read succeeds iff the memory holds the requested bytes. -/
theorem scHandler_read_ok {Tid : Type} (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true) (m m' : Mem) (r : V2.ReadResult n 0) :
    scHandler t (.read n 0 req) m (.ok r) m' ↔
      m' = m ∧ readMem m req.address.toNat n = some (readResultToBytes n r) :=
  Proofs.scHandler_read_ok t n req hstand m m' r

/-- An ordinary SC read aborts iff there is a memory hole at the address. -/
theorem scHandler_read_abort {Tid : Type} (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true) (m m' : Mem) :
    scHandler t (.read n 0 req) m (.error ()) m' ↔
      m' = m ∧ readMem m req.address.toNat n = none :=
  Proofs.scHandler_read_abort t n req hstand m m'

/-- An ordinary SC write iff state transitions via `writeMem`. -/
theorem scHandler_write {Tid : Type} (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor) (data : Fin n → UInt8)
    (tags : Fin 0 → Bool) (hstand : req.accessKind.isStandalone = true) (m m' : Mem) :
    scHandler t (.write n 0 req data tags) m (.ok ()) m' ↔
      m' = writeMem m req.address.toNat (dataToBytes n data) :=
  Proofs.scHandler_write t n req data tags hstand m m'

/-- An SC MFENCE is a no-op: the state is unchanged. -/
theorem scHandler_mfence {Tid : Type} (t : Tid) (m m' : Mem) :
    scHandler t (.barrier .mfence) m () m' ↔ m' = m :=
  Proofs.scHandler_mfence t m m'

/-! ## x86-TSO handler unfoldings -/

section
variable {Tid : Type} [DecidableEq Tid]

/-- An ordinary TSO read succeeds iff `XWeakStep` loads the requested bytes. -/
theorem xTsoHandler_read_ok (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true) (s s' : XState Tid) (r : V2.ReadResult n 0) :
    xTsoHandler t (.read n 0 req) s (.ok r) s' ↔
      XWeakStep s (.load t req.address.toNat (readResultToBytes n r)) s' :=
  Proofs.xTsoHandler_read_ok t n req hstand s s' r

/-- An ordinary TSO read aborts iff there is a memory hole in the thread's read view. -/
theorem xTsoHandler_read_abort (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true) (s s' : XState Tid) :
    xTsoHandler t (.read n 0 req) s (.error ()) s' ↔
      readView s t req.address.toNat n = none ∧ s' = s :=
  Proofs.xTsoHandler_read_abort t n req hstand s s'

/-- An ordinary TSO write iff `XWeakStep` stores the bytes (possibly buffered). -/
theorem xTsoHandler_write (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor) (data : Fin n → UInt8)
    (tags : Fin 0 → Bool) (hstand : req.accessKind.isStandalone = true) (s s' : XState Tid) :
    xTsoHandler t (.write n 0 req data tags) s (.ok ()) s' ↔
      XWeakStep s (.store t req.address.toNat (dataToBytes n data)) s' :=
  Proofs.xTsoHandler_write t n req data tags hstand s s'

/-- A TSO MFENCE step iff `XWeakStep s (.fence t) s'`. -/
theorem xTsoHandler_mfence (t : Tid) (s s' : XState Tid) :
    xTsoHandler t (.barrier .mfence) s () s' ↔ XWeakStep s (.fence t) s' :=
  Proofs.xTsoHandler_mfence t s s'

/-! ## SC → x86-TSO embedding -/

/-- Any SC handler step embeds into an x86-TSO handler step from the `xembed`-lifted state.

This is the per-command analogue of `of_sc_x`: for every command and reply the SC model
supports, the TSO model (from the embedded state) supports it too.  The `xembed` map
threads all buffers empty; stores are flushed immediately in the proof.

**Contrast**: `sb_mfence_forbidden` from `Silmaril.X86.MemoryModel.Tso.Thms` shows that
TSO can admit executions the SC handler cannot, sharpening the asymmetry. -/
theorem sc_to_tso_handler (t : Tid)
    (cmd : V2.Cmd x86Config) (m m' : Mem) (reply : V2.Reply x86Config cmd)
    (h : scHandler t cmd m reply m') :
    xTsoHandler t cmd (xembed m) reply (xembed m') :=
  Proofs.sc_to_tso_handler t cmd m m' reply h

end

end Silmaril.Machine.MemInterface.V2.X86.Bridge
