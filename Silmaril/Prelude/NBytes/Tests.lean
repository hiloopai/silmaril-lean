module

import Silmaril.Prelude.NBytes.Thms
import Silmaril.Prelude.NBytes.Binary.Thms
import Silmaril.Prelude.Span.NBytes.Thms

/-! Tests for `Silmaril.NBytes`.  All checked by the kernel via `decide +kernel`. -/

open Silmaril Silmaril.NBytes Silmaril.NTree
-- NTree also defines `empty`; use NBytes.empty explicitly to avoid ambiguity below.

/-! ## Well-formed constructors -/

-- empty: zero bytes
example : NBytes.empty.wf = true := by decide +kernel
example : NBytes.empty.byteLen = 0 := by decide +kernel

-- leaf with zero bytes (len = 0)
example : (singleton 0 0).wf = true := by decide +kernel
example : (singleton 0 0).byteLen = 0 := by decide +kernel

-- singleton: one byte payload
example : (singleton 1 0xAB).wf = true := by decide +kernel
example : (singleton 1 0xAB).byteLen = 1 := by decide +kernel

-- singleton: multi-byte payload (3 bytes, little-endian)
example : (singleton 3 0xABCDEF).wf = true := by decide +kernel
example : (singleton 3 0xABCDEF).byteLen = 3 := by decide +kernel

-- Raw construction wraps high bits explicitly, while checked construction rejects them.
example : (singleton 1 0x1AB).toList = [0xAB] := by decide +kernel
example : (singletonChecked? 1 0x1AB : Option NBytes) = none := by decide +kernel
example : (singletonChecked? 1 0xAB : Option NBytes).isSome := by decide +kernel
example : (rawPayload 0 0x1234).val.val = 0 := by decide +kernel
example : (rawPayload 1 0x1AB).val.val = 0xAB := by decide +kernel
example : (rawPayload 3 0xAB0000).toList = [0x00, 0x00, 0xAB] := by decide +kernel

-- unary branch
example :
    let t : NBytes := branch [leaf (rawPayload 2 0xBEEF)] [2] 2
    t.wf = true := by decide +kernel

-- binary branch
example :
    let t : NBytes := branch [leaf (rawPayload 1 0xAA), leaf (rawPayload 2 0xBBCC)] [1, 2] 3
    t.wf = true := by decide +kernel

-- nested branches
example :
    let left  : NBytes := branch [leaf (rawPayload 1 0x01), leaf (rawPayload 1 0x02)] [1, 1] 2
    let right : NBytes := branch [leaf (rawPayload 2 0x0304)] [2] 2
    let t : NBytes := branch [left, right] [2, 2] 4
    t.wf = true := by decide +kernel

/-! ## leafBytes expansion -/

-- zero-byte leaf: empty list
example : leafBytes (rawPayload 0 42) = [] := by decide +kernel

-- one-byte leaf: single byte (0xAB = 171)
example : leafBytes (rawPayload 1 0xAB) = [0xAB] := by decide +kernel

-- two-byte leaf: little-endian order
-- 0xBEEF = 48879; byte 0 = 0xEF (= 239), byte 1 = 0xBE (= 190)
example : leafBytes (rawPayload 2 0xBEEF) = [0xEF, 0xBE] := by decide +kernel

-- three-byte leaf: 0xABCDEF; bytes [0xEF, 0xCD, 0xAB]
example : leafBytes (rawPayload 3 0xABCDEF) = [0xEF, 0xCD, 0xAB] := by decide +kernel
example : leafBytes (rawPayload 3 0xAB0000) = [0x00, 0x00, 0xAB] := by decide +kernel

/-! ## toList (byte stream denotation) -/

example : NBytes.empty.toList = [] := by decide +kernel

example : (singleton 0 0).toList = [] := by decide +kernel

example : (singleton 1 0xAB).toList = [0xAB] := by decide +kernel

example : (singleton 2 0xBEEF).toList = [0xEF, 0xBE] := by decide +kernel

-- flat branch: concatenates leaf byte streams
example :
    let t : NBytes := branch [leaf (rawPayload 1 0xAA), leaf (rawPayload 1 0xBB)] [1, 1] 2
    t.toList = [0xAA, 0xBB] := by decide +kernel

-- nested: check in-order byte stream
example :
    let left  : NBytes := branch [leaf (rawPayload 1 0x01), leaf (rawPayload 1 0x02)] [1, 1] 2
    let right : NBytes := branch [leaf (rawPayload 2 0x0304)] [2] 2
    let t : NBytes := branch [left, right] [2, 2] 4
    t.toList = [0x01, 0x02, 0x04, 0x03] := by decide +kernel

/-! ## byteLen -/

example : NBytes.empty.byteLen = 0 := by decide +kernel
example : (singleton 3 0).byteLen = 3 := by decide +kernel
example :
    NBytes.byteLen (branch [leaf (rawPayload 1 0xAA), leaf (rawPayload 2 0xBBCC)] [1, 2] 3 : NBytes) = 3 :=
  by decide +kernel

/-! ## get? routing -/

-- Empty: out of range
example : NBytes.empty.get? 0 = none := by decide +kernel

-- Zero-byte leaf: out of range immediately
example : (singleton 0 0).get? 0 = none := by decide +kernel

-- Single byte: index 0 returns byte, index 1 is out of range
example : (singleton 1 0xAB).get? 0 = some 0xAB := by decide +kernel
example : (singleton 1 0xAB).get? 1 = none := by decide +kernel

-- Multi-byte leaf: routes by byte index
-- 0xBEEF: byte 0 = 0xEF, byte 1 = 0xBE
example : (singleton 2 0xBEEF).get? 0 = some 0xEF := by decide +kernel
example : (singleton 2 0xBEEF).get? 1 = some 0xBE := by decide +kernel
example : (singleton 2 0xBEEF).get? 2 = none := by decide +kernel

-- Flat branch: routes across child caches
-- 0xBBCC: byte 0 = 0xCC, byte 1 = 0xBB
example :
    let t : NBytes := branch [leaf (rawPayload 1 0xAA), leaf (rawPayload 2 0xBBCC)] [1, 2] 3
    t.get? 0 = some 0xAA ∧
    t.get? 1 = some 0xCC ∧
    t.get? 2 = some 0xBB ∧
    t.get? 3 = none :=
  by decide +kernel

-- Nested routing: routes through inner branch caches
example :
    let left  : NBytes := branch [leaf (rawPayload 1 0x01), leaf (rawPayload 1 0x02)] [1, 1] 2
    let right : NBytes := branch [leaf (rawPayload 2 0x0304)] [2] 2
    let t : NBytes := branch [left, right] [2, 2] 4
    t.get? 0 = some 0x01 ∧
    t.get? 1 = some 0x02 ∧
    t.get? 2 = some 0x04 ∧
    t.get? 3 = some 0x03 ∧
    t.get? 4 = none :=
  by decide +kernel

/-! ## ofFin constructor -/

example :
    let children : Fin 2 → NBytes :=
      fun | ⟨0, _⟩ => singleton 1 0xAA | ⟨_, _⟩ => singleton 1 0xBB
    let t := ofFin 2 children
    t.wf = true ∧ t.byteLen = 2 ∧ t.get? 0 = some 0xAA ∧ t.get? 1 = some 0xBB :=
  by decide +kernel

/-! ## toList_length theorem instance check -/

example :
    let t : NBytes := branch [leaf (rawPayload 1 0xAA), leaf (rawPayload 2 0xBBCC)] [1, 2] 3
    t.toList.length = t.byteLen :=
  NBytes.toList_length (by decide +kernel)

/-! ## Binary and span adapters -/

example : (NBytes.toKBytes (NBytes.singleton 2 0xBEEF)).toList = [0xEF, 0xBE] := by
  rw [NBytes.toKBytes_toList_eq]
  decide +kernel

example : (NBytes.ofKBytes (KBytes.leaf 2 0xBEEF)).toList = [0xEF, 0xBE] := by
  have h := NBytes.toList_ofKBytes (KBytes.leaf 2 0xBEEF)
  decide +kernel

example :
    (NBytes.sliceSpan? (NBytes.singleton 3 0xABCDEF) ⟨1, 1⟩).map KBytes.toList =
      some [0xCD] := by decide +kernel

example :
    NBytes.sliceSpan? (NBytes.singleton 3 0xABCDEF) ⟨3, 1⟩ = none := by decide +kernel
