# Core WAT read-back: interoperability statements

This file publishes the statement forms of the Core WAT read-back layers so that the next proof
tracks can run in parallel against fixed interfaces. The binary side is in
[Wasm binary read-back](wasm-binary-readback.md). The Core text grammar factors as
`Text.Core.Encodes = sexpWat3 ⨾ watSyntax` (string ↔ S-expression ↔ module). Each layer proves
one factor and states the shape the next layer consumes.

| Layer | Status | Interface it provides |
| --- | --- | --- |
| L0 lexical | merged (#7785) | `WatDocument` trees render to text that lexes back exactly |
| L1 syntax | merged (#7832; float constants added after) | `WatProfile` modules build to `WatDocument` trees that denote the module |
| L2 parser | open (first pieces on main) | the executable text parser reads the canonical text back |
| L3 printer | open | the `wasm-tools print` port is certified without its runtime check |

## L0: lexical (`renderWatDocument?`)

Generic, for any atom printer `f` (`Silmaril.Formats.SExpEncoding.Wat.Render`,
[`Formats/SExp/WatRender`](../../../Silmaril/Formats/SExp/WatRender/Thms.lean)):

```lean
theorem sexpWatExec?_printDoc (f : Atom → String) (trees : List SExp)
    (h : ∀ x ∈ trees, Printable f x) :
    sexpWatExec? .core3 (String.intercalate "\n" (trees.map (printSExp2With f))) =
      some (listOf trees)
```

- `AtomOK f a`: `f a` is non-empty and lexes as exactly the token `a` whenever a space, `)`, a
  newline or the end of input follows. `Printable f`: proper lists of such atoms, and no list
  whose first element prints starting with `;` or `@`.
- Token lemmas for discharging `AtomOK` with other printers: `lexGo_run` (a run of
  `IsIdChar`s) and `lexGo_str` (a string of `PlainStrChar`s, no escapes).

Canonical renderer (`Silmaril.Wasm.Binaryen.Toolkit`,
[`WatRenderComplete`](../../../Silmaril/Wasm/Binaryen/Toolkit/WatRenderComplete.lean),
predicates in [`WatRenderPrintable`](../../../Silmaril/Wasm/Binaryen/Toolkit/WatRenderPrintable.lean)):

```lean
theorem renderWatDocument?_complete (h : WatDocument tree) :
    ∃ text, renderWatDocument? tree = some text ∧ Wat.sexpWat3 text tree
```

`WatAtomOK`: symbols are non-empty `IsIdChar` runs other than `$…`; identifiers are non-empty
`IsIdChar` names; strings are printable ASCII other than `"` and `\`, shorter than `2 ^ 32`.
`WatPrintable` adds proper lists with no `@`-headed list (an annotation).

**Open L0 tracks** (independent of each other and of L1/L2):

- byte escapes: completeness of the byte-lexer fallback `renderWatByteDocumentWith?` for strings
  with other bytes (printed as `\hh`);
- quoted identifiers `$"…"` for names outside `IsIdChar`;
- annotated documents: a separate `Printable`-style predicate admitting `@`-led lists in the
  accepted forms pinned in `Formats/SExp/WatAnnotation/Tests`, composed with the annotation
  readings of the full checked lexer (`sexpWatFullExec?`, #7772). `WatDocument` stays
  annotation-free, so existing statements do not change. The annotation lexer
  (`EncodingWatAnnotationExec`) stays with its owner in the Formats region.

Any other S-expression WAT printer (for example the full Wax WAT renderer) can reuse
`sexpWatExec?_printDoc` by proving `AtomOK` for its atom printer with the token lemmas.

## L1: syntax (`moduleSyntax?`)

`Silmaril.Wasm.Binaryen.Toolkit.Wat.Total`,
[`WatSyntaxTotal/Thms`](../../../Silmaril/Wasm/Binaryen/Toolkit/WatSyntaxTotal/Thms.lean), with the
profile in [`WatSyntaxTotal/Defs`](../../../Silmaril/Wasm/Binaryen/Toolkit/WatSyntaxTotal/Defs.lean)
stated on the abstract module:

```lean
theorem moduleSyntax?_total (h : WatProfile m) : ∃ x, moduleSyntax? m = some x ∧ WatDocument x
theorem renderModule_complete (h : WatProfile m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Text.Core.Encodes text m
```

Per-builder contract (`Out o`: `o = some x` with `WatPrintable x`; `OutL` its list form):
`valueSyntax?_total`, `refSyntax?_total`, `memorySyntax?_total` (unconditional);
`typeSyntax?_total` (`RecTypeOK`), `instructionSyntax?_total` (`Leaf`),
`constantSyntax?_total` (`ConstOK`), `globalSyntax?_total`, `tableSyntax?_total`,
`dataSyntax?_total`, `elemSyntax?_total`, `exportSyntax?_total` (`NameOK`);
`instructionTreeAt?_total` (`InstrOK m`), `importSyntax?_total`, `functionSyntax?_total`
(against the module context).

**Float constants (covered).** `Leaf` includes `floatConst t b` for every `t` and every bit
pattern `b`. The canonical spelling (`Wat.Print.f32Bits`/`f64Bits`: hexadecimal floats, `inf`,
`nan:0x…`, with a sign) satisfies the float literal grammar with exactly that bit pattern, signed
zeros, infinities, NaN sign and payload, subnormals and normals included:

```lean
theorem f32Bits_FN (bits : BitVec 32) : FN .f32 (Wat.Print.f32Bits bits).toList bits
theorem f64Bits_FN (bits : BitVec 64) : FN .f64 (Wat.Print.f64Bits bits).toList bits
theorem f32Bits_FN_iff (bits b : BitVec 32) : FN .f32 (Wat.Print.f32Bits bits).toList b ↔ b = bits
theorem f64Bits_FN_iff (bits b : BitVec 64) : FN .f64 (Wat.Print.f64Bits bits).toList b ↔ b = bits
theorem floatBitsSyntax?_total (t : FloatType) (bits : BitVec t.width) : Out (floatBitsSyntax? t bits)
```

The bits are computed by the grammar's own `magBits` (Lean core IEEE model, `round` and `pack`),
not by comparing printed strings.

**Open L1 tracks** (each widens `WatProfile` by one family and its spelling lemmas):

- memory and table instructions; vector and lane instructions; data- and element-segment
  instructions;
- names and data with non-literal bytes (needs the L0 byte-escape track).

## L2 and L3

- **L2** consumes L1's output: for `WatProfile m`, the executable source parser applied to
  `moduleSyntax? m` returns `m`. On main: `renderModule_exec_total`, `canonicalReadback?_eq`
  (any successful read-back returns `m`), and `canonicalReadback?_exists_of`, which turns a
  per-subprofile parser-completeness witness `CanonicalTreeParserComplete P` into existence of
  read-back. Parser completeness can be split per production along the L1 contract.
- **L3** certifies `Tools.Print.printModule` (wasmprinter layout, names, folding). It needs its
  own printer law, or an agreement proof with L0 ∘ L1 on unnamed, unfolded output.

## Scope

All statements are about Core 3.0 modules (`Silmaril.Wasm.Module`) and the canonical renderer.
They do not cover the full Wax development's WAT renderer (`Silmaril.Wasm.Wax.Full`), which may
reuse the generic L0 statement.
