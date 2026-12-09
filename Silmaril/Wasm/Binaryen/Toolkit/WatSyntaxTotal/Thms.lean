module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxSound
public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderComplete
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Wasm.Text.Core.FunctionalTypes
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Module
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Float
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ParserDispatcher
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeParser
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeOnlyBridge
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeOnlyText
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryParser
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionParser

/-! # Totality of canonical WAT syntax on `WatProfile`

**Module/tree contract.** On every module of the profile (`WatSyntaxTotal/Defs.lean`),
`Wat.moduleSyntax?` succeeds with a `WatDocument` (`moduleSyntax?_total`). Composed with the
lexical layer (`renderWatDocument?_complete`) and the existing soundness theorem
(`moduleSyntax?_sound`), the canonical renderer prints a text that encodes the module in the Core
3.0 text grammar (`renderModule_complete`).

The production lemmas below are the contract for the text-parser read-back (L2): each names a
syntax builder, the profile condition it needs, and states that the builder succeeds with
printable output. `Out o` and `OutL o` are "`o` is `some` of printable output".
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-! ## Float constants -/

/-- **Exact float spelling.** For every bit pattern, the canonical text of `Wat.Print.f32Bits`
satisfies the float literal grammar with exactly that bit pattern (signed zeros, infinities,
NaN sign and payload, subnormals and normals). -/
theorem f32Bits_FN (bits : BitVec 32) :
    FN .f32 (Silmaril.Wasm.Wat.Print.f32Bits bits).toList bits :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.floatText_FN .f32 bits

/-- **Exact float spelling** for `f64`. -/
theorem f64Bits_FN (bits : BitVec 64) :
    FN .f64 (Silmaril.Wasm.Wat.Print.f64Bits bits).toList bits :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.floatText_FN .f64 bits

/-- The canonical `f32` spelling denotes no other bit pattern (`FN` is functional). -/
theorem f32Bits_FN_iff (bits b : BitVec 32) :
    FN .f32 (Silmaril.Wasm.Wat.Print.f32Bits bits).toList b ↔ b = bits :=
  ⟨fun h => Text.Core.fn_functional h (f32Bits_FN bits), fun h => h ▸ f32Bits_FN bits⟩

/-- The canonical `f64` spelling denotes no other bit pattern. -/
theorem f64Bits_FN_iff (bits b : BitVec 64) :
    FN .f64 (Silmaril.Wasm.Wat.Print.f64Bits bits).toList b ↔ b = bits :=
  ⟨fun h => Text.Core.fn_functional h (f64Bits_FN bits), fun h => h ▸ f64Bits_FN bits⟩

/-- The float spelling builder succeeds for every bit pattern, with printable output. -/
theorem floatBitsSyntax?_total (t : FloatType) (bits : BitVec t.width) :
    Out (floatBitsSyntax? t bits) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.floatBitsSyntax?_out t bits

/-! ## Productions -/

theorem valueSyntax?_total (t : ValType) : Out (valueSyntax? t) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.valueSyntax?_out t

theorem refSyntax?_total (r : RefType) : Out (refSyntax? r) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.refSyntax?_out r

theorem typeSyntax?_total {rt : RecType} (h : RecTypeOK rt) : Out (typeSyntax? rt) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeSyntax?_out h

theorem instructionSyntax?_total {i : Instr} (h : Leaf i) : OutL (instructionSyntax? i) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.leaf_out h

theorem constantSyntax?_total {e : Expr} (h : ConstOK e) : OutL (constantSyntax? e) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.constantSyntax?_out h

/-- Instruction trees, in any context that resolves the module's function types. -/
theorem instructionTreeAt?_total {m : Wasm.Module} {i : Instr} (h : InstrOK m i)
    {I : Text.Core.IdCtx} (hI : CtxFor m I) :
    OutL (instructionTreeAt? I i) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.treeAt?_out h hI

theorem importSyntax?_total {m : Wasm.Module} {im : Import} (h : ImportOK m im) :
    Out (importSyntax? (moduleContextAll m) im) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.importSyntax?_out
    (Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ctxFor_moduleContextAll m) h

theorem functionSyntax?_total {m : Wasm.Module} {f : Func} (h : FuncOK m f) :
    Out (functionSyntax? (moduleContextAll m) f) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.functionSyntax?_out
    (Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ctxFor_moduleContextAll m)
    (Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.anon_moduleContextAll m) h

theorem globalSyntax?_total {g : Global} (h : GlobalOK g) : Out (globalSyntax? g) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.globalSyntax?_out h

theorem tableSyntax?_total {t : Table} (h : TableOK t) : Out (tableSyntax? t) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.tableSyntax?_out h

theorem memorySyntax?_total (mt : MemoryType) : Out (memorySyntax? mt) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.memorySyntax?_out mt

theorem dataSyntax?_total {d : Data} (h : DataOK d) : Out (dataSyntax? d) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.dataSyntax?_out h

theorem elemSyntax?_total {e : Elem} (h : ElemOK e) : Out (elemSyntax? e) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.elemSyntax?_out h

theorem exportSyntax?_total {e : Export} (h : NameOK e.name) : Out (exportSyntax? e) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.exportSyntax?_out h

/-! ## Modules -/

/-- **Totality and admissibility.** -/
theorem moduleSyntax?_total {m : Wasm.Module} (h : WatProfile m) :
    ∃ x, moduleSyntax? m = some x ∧ WatDocument x :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.moduleSyntax?_out h

/-- **End to end.** The canonical renderer prints every module of the profile, and the text
encodes the module in the Core 3.0 text grammar. -/
theorem renderModule_complete {m : Wasm.Module} (h : WatProfile m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Text.Core.Encodes text m := by
  obtain ⟨x, hx, hd⟩ := moduleSyntax?_total h
  obtain ⟨text, ht, hlex⟩ := renderWatDocument?_complete hd
  exact ⟨x, text, hx, ht, x, hlex, moduleSyntax?_sound hx⟩

/-- **Renderer totality with executable lexical read-back.** The profile guarantees a canonical
syntax tree, rendered text, and exact result from the executable WAT lexer. -/
theorem renderModule_exec_total {m : Wasm.Module} (h : WatProfile m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.renderModule_exec_total h

/-- **Executable read-back.** A successful read through the full WAT lexer and source parser
returns exactly the abstract module whose canonical syntax was built. -/
theorem canonicalReadback?_eq {m m' : Wasm.Module}
    (hr : canonicalReadback? m = some m') : m' = m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalReadback?_eq hr

/-- A named subprofile's parser-completeness witness gives existence of executable read-back.
The parser witness is intentionally separate from `WatProfile` renderer totality. -/
theorem canonicalReadback?_exists_of {P : Wasm.Module → Prop}
    (hparser : CanonicalTreeParserComplete P) {m : Wasm.Module}
    (hm : WatProfile m) (hP : P m) : ∃ m', canonicalReadback? m = some m' := by
  obtain ⟨x, text, hx, ht, hlex⟩ := renderModule_exec_total hm
  obtain ⟨m', hp⟩ := hparser hP hx
  refine ⟨m', ?_⟩
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- The dispatcher preserves a single type production when its production parser succeeds. -/
theorem parseFields_single_type {x : Text.SExp} {rt : RecType}
    (hx : ∃ xs, Formats.SExpEncoding.toList? x =
      some (.atom (.sym "type") :: xs))
    (ht : Wat.parseType? x = some rt) :
    Wat.parseFields? [x] = some { types := [rt] } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_single_type hx ht

/-- The dispatcher preserves a single function production when its production parser succeeds. -/
theorem parseFields_single_function {x : Text.SExp} {f : Func}
    (hx : ∃ xs, Formats.SExpEncoding.toList? x =
      some (.atom (.sym "func") :: xs))
    (hf : Wat.parseFunction? x = some f) :
    Wat.parseFields? [x] = some { funcs := [f] } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_single_function hx hf

/-- The dispatcher accumulates a canonical type field followed by a function field. -/
theorem parseFields_type_function {x y : Text.SExp} {rt : RecType} {f : Func}
    (hx : ∃ xs, Formats.SExpEncoding.toList? x =
      some (.atom (.sym "type") :: xs))
    (ht : Wat.parseType? x = some rt)
    (hy : ∃ ys, Formats.SExpEncoding.toList? y =
      some (.atom (.sym "func") :: ys))
    (hf : Wat.parseFunction? y = some f) :
    Wat.parseFields? [x, y] = some { types := [rt], funcs := [f] } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_type_function hx ht hy hf

/-- The canonical type parser reads back any singleton final function type whose numeric
parameter and result lists are supported by the existing value renderer. -/
theorem type_parser_inverse {ps rs : List ValType}
    (hp : ∀ t ∈ ps, NumVal t)
    (hr : ∀ t ∈ rs, NumVal t)
    (hpl : ps.length < 2 ^ 32) (hrl : rs.length < 2 ^ 32) :
    ∃ x, Wat.typeSyntax? (numericType ps rs) = some x ∧
      Wat.parseType? x = some (numericType ps rs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.type_inverse hp hr hpl hrl

/-! ## Syntax-tree read-back of type-only modules

These theorems are about the canonical S-expression tree only: `moduleSyntax?` builds it and
the production parser `Wat.parseSupported?` reads it. Rendering the tree to text
(`renderWatDocument?`) and lexing that text (`sexpWatFullExec?`) are separate layers and are not
composed here. -/

/-- A successful canonical type parse starts with the `type` head that `parseFields?` dispatches
on. -/
theorem parseType_head {x : Text.SExp} {rt : RecType} (h : Wat.parseType? x = some rt) :
    ∃ xs, Formats.SExpEncoding.toList? x = some (.atom (.sym "type") :: xs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseType_head h

theorem function_parser_inverse {I : Text.Core.IdCtx} {type : TypeIdx}
    {b : BitVec IntType.i32.width}
    (hft : ∃ ft, Wat.functionType? I type = some ft ∧ ft.params = [] ∧
      (I ++ { locals := List.replicate ft.params.length none }).Ok) :
    ∃ y, Wat.functionSyntax? I (i32ConstFunction type b) = some y ∧
      Wat.parseFunction? y = some (i32ConstFunction type b) ∧
      ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "func") :: ys) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.function_inverse hft

theorem parseFields_single_i32ConstFunction {I : Text.Core.IdCtx} {type : TypeIdx}
    {b : BitVec IntType.i32.width} {f : Func}
    (hf : f = i32ConstFunction type b)
    (hft : ∃ ft, Wat.functionType? I type = some ft ∧ ft.params = [] ∧
      (I ++ { locals := List.replicate ft.params.length none }).Ok) :
    ∃ y, Wat.functionSyntax? I f = some y ∧ Wat.parseFunction? y = some f ∧
      Wat.parseFields? [y] = some { funcs := [f] } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_single_i32ConstFunction hf hft

/-! The body leaf used by the function-field inverse has an independent production check. -/
theorem i32Const_instruction_parser_inverse {b : BitVec IntType.i32.width} :
    Wat.parseInstructions? [K "i32.const", K (toString b.toNat)] =
      some [.intConst .i32 b] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32Const_parse b

theorem memory_parser_inverse {m : MemoryType} (ha : m.address = .i32) :
    ∃ x, Wat.memorySyntax? m = some x ∧ Wat.parseMemory? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.memory_inverse ha

theorem parseFields_single_memory {x : Text.SExp} {m : MemoryType}
    (hx : ∃ xs, Formats.SExpEncoding.toList? x =
      some (.atom (.sym "memory") :: xs))
    (hm : Wat.parseMemory? x = some m) :
    Wat.parseFields? [x] = some (memoryOnlyModule m) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_single_memory hx hm

/-! **Syntax-tree read-back for one i32 memory field.**

The optional maximum is handled by the production renderer and parser. This theorem uses only the
`Fin (2^64)` bounds carried by `MemoryType`, and makes no external memory-validation claim.
-/
theorem memoryOnly_syntax_readback {m : MemoryType} (ha : m.address = .i32) :
    ∃ x, moduleSyntax? (memoryOnlyModule m) = some x ∧
      Wat.parseSupported? x = some (memoryOnlyModule m) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.memoryOnly_syntax_readback ha

theorem memoryOnly_profile {m : MemoryType} :
    WatProfile (memoryOnlyModule m) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.memoryOnly_profile

theorem memoryOnly_text_roundtrip {m : MemoryType} (ha : m.address = .i32) :
    ∃ x text, moduleSyntax? (memoryOnlyModule m) = some x ∧
      renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some (memoryOnlyModule m) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.memoryOnly_text_roundtrip ha

theorem memoryOnly_canonicalReadback {m : MemoryType} (ha : m.address = .i32) :
    canonicalReadback? (memoryOnlyModule m) = some (memoryOnlyModule m) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.memoryOnly_canonicalReadback ha

def realisticMemory : MemoryType :=
  ⟨.i32, ⟨⟨2 ^ 8, by decide⟩, some ⟨2 ^ 16, by decide⟩⟩⟩

theorem realisticMemory_canonicalReadback :
    canonicalReadback? (memoryOnlyModule realisticMemory) =
      some (memoryOnlyModule realisticMemory) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.realisticMemory_canonicalReadback

/-- **Syntax-tree read-back.** For numeric parameter and result lists, the canonical tree of the
singleton function type module exists and `Wat.parseSupported?` returns exactly that module
from it. -/
theorem typeOnly_syntax_readback {ps rs : List ValType}
    (hp : ∀ t ∈ ps, NumVal t)
    (hr : ∀ t ∈ rs, NumVal t)
    (hpl : ps.length < 2 ^ 32) (hrl : rs.length < 2 ^ 32) :
    ∃ x, moduleSyntax? (typeOnlyModule ps rs) = some x ∧
      Wat.parseSupported? x = some (typeOnlyModule ps rs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeOnly_syntax_readback hp hr hpl hrl

/-- The named parser-completeness obligation holds on the numeric type-only subprofile. -/
theorem numericTypeOnly_parserComplete : CanonicalTreeParserComplete NumericTypeOnly :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeOnly_parserComplete

/-! ## Executable text round trip of type-only modules

`canonicalReadback?` builds the canonical tree, renders it to WAT text, lexes that text with the
executable full WAT lexer and runs `Wat.parseSupported?`. On `NumericTypeOnly` it returns exactly
the source module. -/

/-- Every `NumericTypeOnly` module is in the renderer profile; only its `u32` length bounds are
used. -/
theorem numericTypeOnly_profile {m : Wasm.Module} (h : NumericTypeOnly m) : WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeOnly_profile h

/-- **Executable round trip.** Parser completeness on the subprofile and renderer totality give
read-back, and `canonicalReadback?_eq` identifies it with the source module. -/
theorem numericTypeOnly_canonicalReadback {m : Wasm.Module} (h : NumericTypeOnly m) :
    canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeOnly_canonicalReadback h

/-- The round trip with every executable stage named: canonical tree, rendered WAT text, exact
lexical read-back of the tree, and the supported parser returning the source module. -/
theorem numericTypeOnly_text_roundtrip {m : Wasm.Module} (h : NumericTypeOnly m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeOnly_text_roundtrip h

/-- The executable round trip for explicit parameter and result lists. -/
theorem typeOnly_canonicalReadback {ps rs : List ValType}
    (hp : ∀ t ∈ ps, NumVal t) (hr : ∀ t ∈ rs, NumVal t)
    (hpl : ps.length < 2 ^ 32) (hrl : rs.length < 2 ^ 32) :
    canonicalReadback? (typeOnlyModule ps rs) = some (typeOnlyModule ps rs) :=
  numericTypeOnly_canonicalReadback ⟨ps, rs, hp, hr, hpl, hrl, rfl⟩

/-!
`renderModule_exec_total` discharges executable lexer completeness for canonical output on
`WatProfile`. A total `canonicalReadback?` theorem also needs parser completeness for the
canonical tree. `CanonicalTreeParserComplete` names that exact obligation for a subprofile;
`numericTypeOnly_parserComplete` discharges it for `NumericTypeOnly`, and
`numericTypeOnly_canonicalReadback` composes the two. Other subprofiles need their own parser
completeness witness; `parseSupported?_sound` and `Text.Core.encodes_functional` then identify
the result with the source module (`canonicalReadback?_eq`).
-/

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
