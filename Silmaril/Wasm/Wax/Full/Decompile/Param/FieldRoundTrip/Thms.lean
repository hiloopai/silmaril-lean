module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFieldRoundTrip

/-! # End-to-end source round trip of mixed module fields: render, lex, parse

A module field takes part in the round trip when it satisfies `FieldRT s text`:
* production `Render.field` prints the segment's target as `text`;
* `text` is ASCII;
* `text` is a context-free lexer segment (`LexInt.TextSeg`) to the segment's token kinds;
* the segment is an `Ok` parser segment (`FieldSeqParse`).

* `parseString_render_fields`: for **any** list of fields with these contracts, production
  `Render.render` of the module succeeds, and production `parseString` of the printed text returns
  the module up to locations. This composes `LexInt.lex_join` (#9417) with
  `FieldSeqParse.parseTokens_fieldSeq` (#9405); no per-module lexer or parser loop is needed.
* Field instances:
  * `fieldRT_fnImport`: `import "m" fn f: t;` (#9408's cursor);
  * `fieldRT_globalImport`: `import "m" let|const g: T;` with numeric `T`.

  For both, the module-name bytes `m` are arbitrary, and the identifiers `f`, `t`, `g` satisfy
  `IdentOk` with their actual follower (`:` or `;`). `IdentOk` is decidable: an ASCII
  identifier that is not a keyword and that the lexer reads as one token.
* `parseString_render_imports`: any interleaving of function and global imports round-trips
  through production render, lex and parse.

The lexer side uses the lexer lane's step lemmas (`Steps`, `OpTree.seg_fixed`/`seg_space`,
`StringLit.step_stringLit`) read-only. The generic `textSeg_importLine` covers the shared
`import "m" kw x: y;` line.

**Scope.** Not covered:
* non-ASCII text, or identifiers outside `IdentOk`;
* global and function *definitions*, whose bodies need expression-level `TextSeg`s that are not
  yet provided;
* exported globals.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

/-- **Render, then `parseString`, of any module whose fields have round-trip contracts.** -/
theorem parseString_render_fields (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.parseString_render_fields rts h

/-- The function import line is a context-free lexer segment. -/
theorem textSeg_fnImport (m : List UInt8) (f t : String) (hf : IdentOk f ':' = true)
    (ht : IdentOk t ';' = true) : TextSeg (fnImportText m f t) (fnImportToks m f t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.textSeg_fnImport m f t hf ht

/-- The global import line is a context-free lexer segment. -/
theorem textSeg_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType)
    (hg : IdentOk g ':' = true) :
    TextSeg (globalImportText m isMut g T) (globalImportToks m isMut g T) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.textSeg_globalImport m isMut g T hg

/-- The function import's round-trip contract. -/
theorem fieldRT_fnImport (m : List UInt8) (f t : String) (hf : IdentOk f ':' = true)
    (ht : IdentOk t ';' = true) : FieldRT (fnImportSeg m f t) (fnImportText m f t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.fieldRT_fnImport m f t hf ht

/-- The global import's round-trip contract. -/
theorem fieldRT_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType)
    (hg : IdentOk g ':' = true) :
    FieldRT (globalImportSeg m isMut g T) (globalImportText m isMut g T) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.fieldRT_globalImport m isMut g T hg

/-- **A mixed import module** round-trips through production render, lex and parse. -/
theorem parseString_render_imports (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
        p = (fnImportSeg m f t, fnImportText m f t)) ∨
      (∃ m isMut g T, IdentOk g ':' = true ∧
        p = (globalImportSeg m isMut g T, globalImportText m isMut g T))) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.parseString_render_imports rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
