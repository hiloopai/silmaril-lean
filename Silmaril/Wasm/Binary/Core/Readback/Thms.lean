module

public import Silmaril.Wasm.Binary.Core.Readback.Defs
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Proofs.Wasm.Binary.Core.Readback.Limit

/-! # Completeness of the executable decoder

Every reader of `Binary.Core.Decode` reads back every encoding its grammar production admits,
for every set of encoding forms `F` (`Complete G p`, `Readback/Defs.lean`). Composed over the
whole module grammar, this gives `decode?_complete`: whenever `b` encodes `m` in the
specification's grammar, `decode? b = some m` — provided every function of `m` has at most
`Decode.maxLocals = 50000` locals.

**The one target restriction.** The format allows up to `2 ^ 32 - 1` locals per function;
the decoder rejects more than `maxLocals` (the implementation limit of `wasm-tools` and V8)
so that it never materializes a huge `List.replicate`. No other restriction is needed: custom
sections anywhere, empty or omitted sections, non-minimal LEB128 integers, explicit
(`0x4F`/`0x50`) or bare sub types, singleton or `0x4E` groups, implicit or explicit table
initializers, all eight element kinds and all three data kinds are read back.

**Soundness and completeness are separate laws.** `decode?_sound` (`DecodeSound.lean`) is a
law about the decoder's *admitted outputs*; `decode?_complete` here says which *inputs* it
admits. Together (`decode?_eq_some_iff`), on modules within the locals limit, the decoder is
exactly the specification's relation `Encodes`. Output agreement is characterized through the
grammar, not through the decoder itself (`decode?_eq_iff`): two inputs decode alike exactly
when they encode the same module, so custom sections, LEB128 widths, omitted empty sections and
the optional encoding forms are the erased fields.
-/

@[expose] public section

namespace Silmaril.Wasm.Binary.Core.Decode

open Silmaril.Wasm

/-! ## Integers, vectors and names -/

theorem readByte_complete : Complete Byte readByte :=
  Proofs.Wasm.Binary.Core.Readback.readByte_complete

/-- `0 < N` is needed: `UN 0 [0x00] 0` holds but `readU 0` reads no byte. -/
theorem readU_complete {N : Nat} (hN : 0 < N) : Complete (UN N) (readU N) :=
  Proofs.Wasm.Binary.Core.Readback.readU_complete hN

theorem readS_complete {N : Nat} (hN : 0 < N) : Complete (SN N) (readS N) :=
  Proofs.Wasm.Binary.Core.Readback.readS_complete hN

theorem readIdx_complete {k : IndexKind} : Complete Index (readIdx (k := k)) :=
  Proofs.Wasm.Binary.Core.Readback.readIdx_complete

/-- A vector is read back when its element reader is complete and no element encoding is
empty (the decoder bounds the count by the bytes left). -/
theorem readVec_complete {α : Type} {G : Bytes → α → Prop} {f : DecodeM α}
    (hf : Complete G f) (hne : ∀ {b a}, G b a → b ≠ []) : Complete (Vec G) (readVec f) :=
  Proofs.Wasm.Binary.Core.Readback.readVec_complete hf hne

theorem readName_complete : Complete Name readName :=
  Proofs.Wasm.Binary.Core.Readback.readName_complete

/-! ## Types -/

theorem readValType_complete {F : Forms} : Complete (ValType F) readValType :=
  Proofs.Wasm.Binary.Core.Readback.valType_complete

theorem readRefType_complete {F : Forms} : Complete (RefType F) readRefType :=
  Proofs.Wasm.Binary.Core.Readback.refType_complete

theorem readBlockType_complete {F : Forms} : Complete (BlockType F) readBlockType :=
  Proofs.Wasm.Binary.Core.Readback.blockType_complete

theorem readRecType_complete {F : Forms} : Complete (RecType F) readRecType :=
  Proofs.Wasm.Binary.Core.Readback.recType_complete

theorem readLimits_complete {F : Forms} : Complete (Limits F) readLimits :=
  Proofs.Wasm.Binary.Core.Readback.limits_complete

theorem readTableType_complete {F : Forms} : Complete (TableType F) readTableType :=
  Proofs.Wasm.Binary.Core.Readback.tableType_complete

/-! ## Instructions and module entries -/

theorem readMemArg_complete {F : Forms} : Complete (Memarg F) readMemArg :=
  Proofs.Wasm.Binary.Core.Readback.memArg_complete

/-- Instruction sequences, with either terminator, for any fuel above their length. -/
theorem readSeq_complete {F : Forms} {b : Bytes} {is : List Wasm.Instr} (h : Instrs F b is)
    {t : UInt8} (ht : t = 0x0B ∨ t = 0x05) (fuel : Nat) (hf : b.length + 1 ≤ fuel) :
    ReadsBack (readSeq fuel) (b ++ [t]) (is, t) :=
  Proofs.Wasm.Binary.Core.Readback.readSeq_complete h ht fuel hf

theorem readExpr_complete {F : Forms} : Complete (Expr F) readExpr :=
  Proofs.Wasm.Binary.Core.Readback.readExpr_complete

theorem readImport_complete {F : Forms} : Complete (Import F) readImport :=
  Proofs.Wasm.Binary.Core.Readback.import_complete

theorem readExport_complete : Complete Export readExport :=
  Proofs.Wasm.Binary.Core.Readback.export_complete

theorem readGlobal_complete {F : Forms} : Complete (Global F) readGlobal :=
  Proofs.Wasm.Binary.Core.Readback.global_complete

theorem readTable_complete {F : Forms} : Complete (Table F) readTable :=
  Proofs.Wasm.Binary.Core.Readback.table_complete

theorem readElem_complete {F : Forms} : Complete (Elem F) readElem :=
  Proofs.Wasm.Binary.Core.Readback.elem_complete

theorem readData_complete {F : Forms} : Complete (Data F) readData :=
  Proofs.Wasm.Binary.Core.Readback.data_complete

/-- A code entry, when its function has at most `maxLocals` locals. -/
theorem readCode_complete {F : Forms} {b : Bytes} {code : List Wasm.ValType × Wasm.Expr}
    (h : Code F b code) (hmax : code.1.length ≤ maxLocals) : ReadsBack readCode b code :=
  Proofs.Wasm.Binary.Core.Readback.code_complete h hmax

/-! ## Modules -/

theorem decodeModule_complete {F : Forms} {b : ByteArray} {m : Wasm.Module}
    (h : Module F b.data.toList m) (hmax : ∀ f ∈ m.funcs, f.locals.length ≤ maxLocals) :
    decodeModule b = .ok m :=
  Proofs.Wasm.Binary.Core.Readback.decodeModule_complete h hmax

end Silmaril.Wasm.Binary.Core.Decode

namespace Silmaril.Wasm.Binary.Core

open Silmaril.Wasm

/-- Modules whose functions all have at most `Decode.maxLocals` locals: the decoder's only
restriction beyond the grammar. -/
def WithinLocalsLimit (m : Wasm.Module) : Prop :=
  ∀ f ∈ m.funcs, f.locals.length ≤ Decode.maxLocals

/-- **Completeness.** The decoder reads back every module the grammar relates to the input,
for every set of encoding forms. -/
theorem decode?_complete {F : Forms} {b : ByteArray} {m : Wasm.Module}
    (h : Module F b.data.toList m) (hmax : WithinLocalsLimit m) : decode? b = some m :=
  Proofs.Wasm.Binary.Core.Readback.decode?_complete h hmax

/-- **Exactness** on modules within the locals limit: the decoder is the specification's
relation (soundness one way, completeness the other). -/
theorem decode?_eq_some_iff {b : ByteArray} {m : Wasm.Module} (hmax : WithinLocalsLimit m) :
    decode? b = some m ↔ Encodes b.data.toList m :=
  ⟨decode?_sound, fun h => decode?_complete h hmax⟩

/-- Every module the decoder returns is within the locals limit (the decoder checks it). -/
theorem decode?_withinLocalsLimit {b : ByteArray} {m : Wasm.Module} (h : decode? b = some m) :
    WithinLocalsLimit m :=
  Proofs.Wasm.Binary.Core.Readback.decode?_limit h

/-- **Exactness**, unconditionally: the decoder returns `m` exactly when `b` encodes `m` and
`m` is within the locals limit. -/
theorem decode?_eq_some_iff' {b : ByteArray} {m : Wasm.Module} :
    decode? b = some m ↔ Encodes b.data.toList m ∧ WithinLocalsLimit m :=
  ⟨fun h => ⟨decode?_sound h, decode?_withinLocalsLimit h⟩, fun h => decode?_complete h.1 h.2⟩

/-- The decoder fails exactly on inputs that encode no module within the locals limit. -/
theorem decode?_eq_none_iff {b : ByteArray} :
    decode? b = none ↔ ∀ m, Encodes b.data.toList m → ¬ WithinLocalsLimit m := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun m => by rw [Ne, decode?_eq_some_iff']; tauto

/-- **Writer interface.** For bytes any sound writer produced (`Encodes b m`), decoding returns
`m` exactly within the locals limit, and fails otherwise. -/
theorem decode?_of_encodes {b : ByteArray} {m : Wasm.Module} (h : Encodes b.data.toList m) :
    (decode? b = some m ↔ WithinLocalsLimit m) ∧ (decode? b = none ↔ ¬ WithinLocalsLimit m) :=
  ⟨⟨fun hd => decode?_withinLocalsLimit hd, decode?_complete h⟩, by
    rw [decode?_eq_none_iff]
    exact ⟨fun hn hl => hn m h hl, fun hn m' h' hl => hn (functional h' h ▸ hl)⟩⟩

/-- **Output agreement, characterized through the grammar.** For inputs encoding modules
within the limit, the decoder agrees on them exactly when they encode the same module. -/
theorem decode?_eq_iff {b₁ b₂ : ByteArray} {m₁ m₂ : Wasm.Module}
    (h₁ : Encodes b₁.data.toList m₁) (h₂ : Encodes b₂.data.toList m₂)
    (hm₁ : WithinLocalsLimit m₁) (hm₂ : WithinLocalsLimit m₂) :
    decode? b₁ = decode? b₂ ↔ m₁ = m₂ := by
  rw [decode?_complete h₁ hm₁, decode?_complete h₂ hm₂, Option.some.injEq]

end Silmaril.Wasm.Binary.Core
