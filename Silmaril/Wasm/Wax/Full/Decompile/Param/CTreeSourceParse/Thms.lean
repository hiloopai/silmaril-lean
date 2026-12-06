module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeSourceParse

/-! # The plain source-WAT expression cursor on constant-tree bodies

The production text parser reads the identifier-form body of every constant tree, for every bit
pattern of every constant:
* **Integer literals** (`integer_intSpelling`): `Source.integer? N` reads the signed decimal
  spelling `Literal.intSpelling b` of any `b : BitVec N` (`0 < N`) as exactly `b`. The text
  relation `IN N (intSpelling b) b` holds (`Literal.in_intSpelling`), so `b` is a candidate.
  `IN` is functional, so the first candidate is `b`. There is no finite case split over
  values.
* **One constant** (`plain_const`): `Source.plain?` reads `t.const s` as `intConst t b`, leaving
  the remaining tokens untouched, for every remainder.
* **The cursor** (`ccursor`): in any context whose locals are exactly `x_0`, `x_1`, the plain
  `Source.exprFuel?` with fuel at least the token count reads `c.srcToks ++ rest` as exactly
  `c.code`, followed by what it reads from `rest`.
* **The expression** (`cexpr_srcToks`): `Source.expr? I c.srcToks` reads exactly `c.code`.

These are the plain parsers that `Source.func?` uses, the path `Source.field?` takes for function
fields. Expression level only: no statement about rendering, lexing, `func?` or `module?`.
Identifier-form tokens, not canonical Core WAT; text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- `Source.integer?` reads the signed decimal spelling of any `b` as `b`. -/
theorem integer_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) :
    (Source.integer? N (.atom (.sym (Literal.intSpelling b)))).map Subtype.val = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.integer_intSpelling hN b

/-- `t.const s` is read as `intConst t b`, for every remainder. -/
theorem plain_const (I : IdCtx) (t : IntType) (b : BitVec t.width) (rest : List Text.SExp) :
    ((Source.plain? I ((CTree.lit (t := t) b).srcToks ++ rest)).map
      fun p => (p.instruction, p.rest)) = some (.intConst t b, rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.plain_const I t b rest

/-- **The cursor**: a constant tree's body tokens are read as exactly its code, then the rest. -/
theorem ccursor (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (c : CTree t) (f : Nat) (rest : List Text.SExp) (hf : c.srcToks.length ≤ f) :
    (Source.exprFuel? f I (c.srcToks ++ rest)).map Subtype.val =
      (Source.exprFuel? (f - c.code.length) I rest).map fun d => c.code ++ d.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.ccursor I h t c f rest hf

/-- **The expression**: `Source.expr?` reads a constant tree's body tokens as exactly its code. -/
theorem cexpr_srcToks (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (c : CTree t) : (Source.expr? I c.srcToks).map Subtype.val = some c.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.cexpr_srcToks I h t c

end Silmaril.Wasm.Wax.Full.Decompile.Param
