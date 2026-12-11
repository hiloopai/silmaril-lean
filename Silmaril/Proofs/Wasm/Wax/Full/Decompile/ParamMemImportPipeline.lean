module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsDefs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Thms
import Silmaril.Wasm.Binaryen.Exe.EncodeExportsThms
import Silmaril.Wasm.Binaryen.Exe.EncodeSound
import Silmaril.Wasm.Binary.Core.Readback.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemImportPipeline

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly Silmaril.Wasm.Binaryen.Exe

variable (md nm : String) (mt : Silmaril.Wasm.MemoryType)

/-- Specialize the independent attributed-import grammar to the renderer's identifier. -/
theorem parse_text :
    ∃ p, parseString (text md nm mt) = .ok p ∧ relocModule Loc.dummy p = ast md nm mt {} := by
  unfold ast
  rw [MemPlain.memName_zero]
  have h := MemImportSource.parseString_memImport md.toUTF8.toList nm.toUTF8.toList "m_0"
    (MemPlain.waxAddr mt.address) (UInt64.ofNat mt.limits.min.val)
    (mt.limits.max.map fun x => UInt64.ofNat x.val) (by decide)
  simpa only [text, MemImportSource.text, MemImportParse.memImportSeg, MemImportParse.importAttr] using h

/-- The import section's size check subsumes both name checks. All other sections are empty. -/
theorem encode_decode (hv : mt.Valid)
    (hs : 2 + (nameBytes md).length + (nameBytes nm).length + (MemPlain.memBytes mt).length < 2 ^ 32) :
    ∃ bs, encodeModule? (core md nm mt) = .ok bs ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (core md nm mt) := by
  have hd := nameBytes_length md
  have hn := nameBytes_length nm
  have em := (encName_eq_ok md (nameBytes md)).2 ⟨by omega, rfl⟩
  have en := (encName_eq_ok nm (nameBytes nm)).2 ⟨by omega, rfl⟩
  let body := [1] ++ nameBytes md ++ nameBytes nm ++ [2] ++ MemPlain.memBytes mt
  have hi : encVec encImport [⟨md, nm, .memory mt⟩] = .ok body := by
    have one : encU 1 = [1] := by rw [encU]; simp
    simp [body, encVec, encList, encImport, em, en, MemPlain.encMemory_memBytes mt hv,
      encU32, bind, Except.bind, pure, Except.pure, one, List.append_assoc]
  have len : body.length < 2 ^ 32 := by
    simp only [body, List.length_append, List.length_singleton]
    omega
  let sec := [2] ++ encU body.length ++ body
  have he := (encSection_eq_ok 2 1 body sec).2 (.inr ⟨by decide, len, rfl⟩)
  have hw : encodeModule? (core md nm mt) = .ok (header ++ sec) := by
    unfold encodeModule? encodeModuleWith?
    have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
      fun _ _ => rfl
    have empty (n : UInt8) (bs : List UInt8) : encSection n 0 bs = .ok [] := rfl
    simp only [core, hi, List.length_singleton, List.length_nil, hb, he, empty,
      Option.isSome_none, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
    with_unfolding_all rfl
  refine ⟨_, hw, ?_⟩
  exact Silmaril.Wasm.Binary.Core.Decode.decodeModule_complete (b := ⟨(header ++ sec).toArray⟩)
    (by simpa using encodeModule?_sound hw) (by intro f hf; simp [core] at hf)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemImportPipeline
