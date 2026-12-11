module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Source
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Resolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Wat

public section

/-! # Exact readback of independent memory and global sections

Both lists may be empty or have arbitrary length. Each memory can be memory32 or
memory64 with an optional maximum. Each global independently chooses mutability
and any i32 constant. No other sections or inline exports occur.

Only memory validity is needed through the Core fixed point. Grammar inputs
may have custom sections or padded integers. The reader's locals cap is vacuous
here. Positive canonical output uses the exact Core writer bounds in `Fits`.
The WAT result uses the toolkit's canonical Core syntax and its memory32 reader.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Binary.Core Silmaril.Wasm.Binaryen.Exe

/-- Generated global identifiers are safe at any index and token boundary. -/
theorem globalIdent (i : Nat) (c : Char) (hc : Lex.idCont c = false) :
    Param.FieldRoundTrip.IdentOk (Convert.globalName i) c = true :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.globalIdent i c hc

/-- Both field passes can resume on any suffix after a run of constant globals. -/
theorem lowerPrefix (ss : List Site) (tail : Module Loc) (st : Lower.FieldState) (C : Lower.FieldCtx)
    (fr : List (String × String × Bool)) (cd : Bool)
    (hc : C.cfg = Elab.configWith fr cd) (hf : C.opts.collectForms = false) :
    Lower.lowerFieldsRec (ss.map Site.field ++ tail) st C =
      Lower.lowerFieldsRec tail (advance ss st C) C :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.lowerPrefix ss tail st C fr cd hc hf

/-- Resolution forgets arbitrary symbolic names at the payload boundary.
This says nothing about name metadata. -/
theorem resolve (ms : List Param.MemGlobal.Row) (gs : List (Option String × Cell)) :
    ∃ o, Resolve.module_ {} (text ms gs) = .ok o ∧
      Bridge.toTarget (core (ms.map Prod.snd) (gs.map Prod.snd)) = .ok o.payload :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.resolve ms gs

variable (ms : List Wasm.MemoryType) (gs : List Cell)

theorem validates_iff : (Validation.validate? (core ms gs)).isSome ↔ ∀ mt ∈ ms, mt.Valid :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.validates_iff ms gs

theorem fields (hv : ∀ mt ∈ ms, mt.Valid) : Fields (core ms gs) (ast ms gs) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.fields ms gs hv

/-- Local field contracts are independent of validation. -/
theorem readable : Readable (ast ms gs) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.readable ms gs

theorem located (hv : ∀ mt ∈ ms, mt.Valid) (p : Module Loc) (hp : relocModule Loc.dummy p = ast ms gs) :
    Lower.lowerModule p = .ok (lowered ms gs) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.located ms gs hv p hp

theorem compile (hv : ∀ mt ∈ ms, mt.Valid) (p : Module Loc) (hp : relocModule Loc.dummy p = ast ms gs) :
    RoundTrip.compileCore p = .ok (core ms gs) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.compile ms gs hv p hp

/-- Necessary and sufficient conditions for the exact Core fixed point. -/
theorem pipeline_iff :
    RoundTrip.pipeline (core ms gs) = .ok (core ms gs) ↔ ∀ mt ∈ ms, mt.Valid :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.pipeline_iff ms gs

/-- The direct AST and the actual located parse both compile to the input. Every
grammar encoding supplies that same AST and the resolved output's plain payload. -/
theorem stages (hv : ∀ mt ∈ ms, mt.Valid) :
    let m := core ms gs
    let d := ast ms gs
    Convert.decompile m = .ok d ∧ RoundTrip.compileCore d = .ok m ∧
    ∃ s p o, Render.render d = .ok s ∧ parseString s = .ok p ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = d ∧ Lower.lowerModule p = .ok (lowered ms gs) ∧
      Resolve.module_ {} (lowered ms gs) = .ok o ∧ Bridge.toTarget m = .ok o.payload ∧
      Bridge.toCoreModule o.payload = .ok (m, Bridge.Layout.plain m) ∧
      (Bridge.validateCore? o.payload).isSome ∧ RoundTrip.compileCore p = .ok m ∧
      ∀ b : ByteArray, Encodes b.data.toList m →
        Decode.decodeModule b = .ok m ∧ Bridge.decodeTarget b = .ok o.payload ∧
        Convert.decompileBytes b = .ok d :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.stages ms gs hv

/-- The same validity criterion is necessary and sufficient at any grammar input. -/
theorem grammar_iff (b : ByteArray) (he : Encodes b.data.toList (core ms gs)) :
    (∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ RoundTrip.compileCore p = .ok (core ms gs)) ↔
      ∀ mt ∈ ms, mt.Valid :=
  (RoundTrip.pipeline_iff_bytes (Decode.decodeModule_complete he (by simp [core]))).symm.trans
    (pipeline_iff ms gs)

/-- If every memory in `ms` is valid, the Core writer succeeds exactly when both
entry counts and both section payload lengths fit in u32. -/
theorem encode_iff (hv : ∀ mt ∈ ms, mt.Valid) (bs : List UInt8) :
    encodeModule? (core ms gs) = .ok bs ↔ Fits ms gs ∧ bs = bytes ms gs :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.encode_iff ms gs hv bs

/-- If every memory in `ms` is valid, every grammar encoding of `core ms gs` compiles
back to that exact Core module. Re-encoding agrees with canonicalization. -/
theorem grammar (hv : ∀ mt ∈ ms, mt.Valid) (b : ByteArray)
    (he : Encodes b.data.toList (core ms gs)) :
    ∃ s p, Convert.decompileBytes b = .ok (ast ms gs) ∧
      Render.render (ast ms gs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = ast ms gs ∧ RoundTrip.compileCore p = .ok (core ms gs) ∧
      ∀ bs, ((RoundTrip.compileCore p >>= encodeModule?) = .ok bs ↔ canonical? b = some bs) ∧
        (canonical? b = some bs ↔ Fits ms gs ∧ bs = bytes ms gs) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.grammar ms gs hv b he

/-- Positive byte equality on the Core writer’s own output. -/
theorem fixpoint (hv : ∀ mt ∈ ms, mt.Valid) (hf : Fits ms gs) :
    let bs := bytes ms gs
    let b : ByteArray := ⟨bs.toArray⟩
    encodeModule? (core ms gs) = .ok bs ∧ Decode.decodeModule b = .ok (core ms gs) ∧
    ∃ s p, Convert.decompileBytes b = .ok (ast ms gs) ∧
      Render.render (ast ms gs) = .ok s ∧ parseString s = .ok p ∧
      RoundTrip.compileCore p = .ok (core ms gs) ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs ∧ canonical? b = some bs :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.fixpoint ms gs hv hf

open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Formats.SExpEncoding.Wat

/-- The separate canonical Core WAT path is available for memory32 declarations. -/
theorem wat (ha : ∀ mt ∈ ms, mt.address = .i32) :
    ∃ x s, moduleSyntax? (core ms gs) = some x ∧ renderWatDocument? x = some s ∧
      sexpWatFullExec? .core3 s = some x ∧ parseSupported? x = some (core ms gs) :=
  numericTypeImportsMemoriesGlobals_text_roundtrip
    (Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.watProfile ms gs ha)

/-- Canonical Core WAT readback after the Wax round trip. -/
theorem watAfterWax (hv : ∀ mt ∈ ms, mt.Valid) (ha : ∀ mt ∈ ms, mt.address = .i32) :
    (RoundTrip.pipeline (core ms gs)).toOption.bind canonicalReadback? = some (core ms gs) := by
  rw [(pipeline_iff ms gs).mpr hv]; simp only [Except.toOption, Option.bind_some]
  exact numericTypeImportsMemoriesGlobals_canonicalReadback
    (Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.watProfile ms gs ha)

end Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
