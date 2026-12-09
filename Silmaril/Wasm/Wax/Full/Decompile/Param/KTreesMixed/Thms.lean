module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixed.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesMixed

/-! # The bounded mixed flat/folded cursor on `KTree` bodies

This is the S-expression level of mixed body spellings. There is no field, module, text,
`textCore` or validation claim. Wax prints bodies flat; this is not its output format.

**Admissible partitions** (`KMix`, see `KTreesMixed.Defs`). At each node, either the whole
subtree is one folded item, or the node's flat words follow its operands' spellings. Both keep
source-order postorder. `KMix.flat c` is the all-flat plan, with tokens `c.srcToks`
(`toks_flat`). `KMix.fold c` is the all-folded plan, with tokens `[c.ftree.sexp]`. A flat token
inside a folded operand list is not admissible.

**The cursor** (`exprFuel_mix`). Given:
* the parameters' locals `$x_0`, `$x_1`;
* function names `kFuncNames n`, with `n ≤ 2 ^ 32`;
* every call below `n`;
* fuel at least `m.fuel`,

production `Source.exprFuel?` reads `m.toks ++ rest` as `c.code` followed by the rest's code. It
uses `m.steps` fuel. The proof is by induction on the plan. Flat nodes use the flat step lemmas
(`plain_leaf`, `plain_const`, `plain_op`, `plain_call`). Folded items use `foldedFuel_ftree`
with the discharged `ftree_reads`, so the generated body is never assumed to parse.

**At `Source.expr?`'s own budget** (`expr_mix`), `m.fuel` is bounded by the budget, so no fuel
hypothesis remains. `expr_mixSample` is a kernel-checked mixed instance with a folded call
under a flat operator.

No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding

/-- The all-flat plan spells the flat source tokens. -/
theorem toks_flat {t : IntType} (c : KTree t) : (KMix.flat c).toks = c.srcToks :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixed.flat_toks c

/-- **The mixed cursor**, with explicit fuel. -/
theorem exprFuel_mix (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} {c : KTree t} (m : KMix c)
    (hc : c.callsBelow n = true) (f : Nat) (rest : List SExp) (hf : m.fuel ≤ f) :
    (Source.exprFuel? f I (m.toks ++ rest)).map Subtype.val =
      (Source.exprFuel? (f - m.steps) I rest).map fun d => c.code ++ d.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixed.mix_cursor I h n hF hn m hc f rest hf

/-- **The mixed body read** at `Source.expr?`'s own budget. -/
theorem expr_mix (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} {c : KTree t} (m : KMix c)
    (hc : c.callsBelow n = true) :
    (Source.expr? I m.toks).map Subtype.val = some c.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixed.expr_mix I h n hF hn m hc

/-- A mixed plan: `(call $f_1 (local.get $x_0) (i32.const 7)) local.get $x_1 i32.add`. -/
def mixSample : KMix (t := .i32) (.bin .add (.call 1 (.param 0) (.lit 7)) (.param 1)) :=
  .bin .add (.fold _) (.param 1)

/-- The mixed sample reads as its tree's code, in the context `$x_0`, `$x_1`; `$f_0`, `$f_1`. -/
theorem expr_mixSample :
    (Source.expr? { locals := [some "x_0", some "x_1"], funcs := kFuncNames 2 }
      mixSample.toks).map Subtype.val =
      some (KTree.bin (t := .i32) .add (.call 1 (.param 0) (.lit 7)) (.param 1)).code :=
  expr_mix _ rfl 2 rfl (by decide) mixSample rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
