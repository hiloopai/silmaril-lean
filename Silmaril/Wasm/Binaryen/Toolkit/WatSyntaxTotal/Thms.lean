module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxSound
public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderComplete
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Module
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ParserDispatcher
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeParser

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

theorem parseType_head {x : Text.SExp} {rt : RecType}
    (h : Wat.parseType? x = some rt) :
    ∃ xs, Formats.SExpEncoding.toList? x = some (.atom (.sym "type") :: xs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseType_head h

/-!
`renderModule_exec_total` discharges executable lexer completeness for canonical output on
`WatProfile`. A total `canonicalReadback?` theorem still needs parser completeness for the
canonical tree. `CanonicalTreeParserComplete` names that exact obligation for a subprofile.
Once `Wat.parseSupported?` is shown to return a module on that tree,
`parseSupported?_sound` and `Text.Core.encodes_functional` identify it with the source module.
-/

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
