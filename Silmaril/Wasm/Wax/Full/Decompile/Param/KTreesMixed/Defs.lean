module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Defs

/-! # Mixed flat/folded spellings of a `KTree` body

A spelling plan `KMix c` fixes, at each node of the tree `c`, one of two forms:
* **fold**: the whole subtree as one folded item `c.ftree.sexp`, whose operands are again
  folded;
* **flat**: the operands' spellings, then the node's own flat words. These are
  `local.get $x_k`, `t.const spelling`, the operator mnemonic, or `call $f_j`, exactly as in
  `KTree.srcToks`.

`KMix.toks` is the plan's S-expression sequence. In both forms the instructions appear in
**source-order postorder**:
* `KMix.flat c` is the all-flat plan, whose tokens are `c.srcToks`;
* `KMix.fold c` is the all-folded plan, whose tokens are `[c.ftree.sexp]`;
* every other plan folds some self-contained subtrees.

These are the only admissible partitions. A flat token inside a folded operand list is not
one, so this is not arbitrary mixed WAT, nor Wax's output format (Wax prints flat).

`KMix.steps` counts the plan's top-level reads. `KMix.fuel` is the parser fuel the cursor asks
for.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding

/-- A spelling plan for a tree: fold a subtree, or spell a node flat after its operands. -/
inductive KMix {t : Silmaril.Wasm.IntType} : KTree t → Type where
  | fold (c : KTree t) : KMix c
  | param (k : Fin 2) : KMix (.param k)
  | lit (b : BitVec t.width) : KMix (.lit b)
  | bin (o : Silmaril.Wasm.IntBinOp) {a b : KTree t} : KMix a → KMix b → KMix (.bin o a b)
  | call (j : Nat) {a b : KTree t} : KMix a → KMix b → KMix (.call j a b)

namespace KMix

variable {t : Silmaril.Wasm.IntType}

/-- The plan's S-expression sequence, in source-order postorder. -/
def toks : {c : KTree t} → KMix c → List SExp
  | _, .fold c => [c.ftree.sexp]
  | _, .param k => (KTree.param (t := t) k).srcToks
  | _, .lit b => (KTree.lit (t := t) b).srcToks
  | _, .bin o ma mb => ma.toks ++ mb.toks ++ [.atom (.sym (opKeyword t o))]
  | _, .call j ma mb =>
    ma.toks ++ mb.toks ++ [.atom (.sym "call"), .atom (.id (Convert.funcName j))]

/-- The number of top-level reads: one per folded item and per flat instruction. -/
def steps : {c : KTree t} → KMix c → Nat
  | _, .fold _ => 1
  | _, .param _ => 1
  | _, .lit _ => 1
  | _, .bin _ ma mb => ma.steps + mb.steps + 1
  | _, .call _ ma mb => ma.steps + mb.steps + 1

/-- The parser fuel the cursor asks for. -/
def fuel : {c : KTree t} → KMix c → Nat
  | _, .fold c => c.ftree.need + 1
  | _, .param _ => 1
  | _, .lit _ => 1
  | _, .bin _ ma mb => ma.fuel + mb.fuel + 1
  | _, .call _ ma mb => ma.fuel + mb.fuel + 1

/-- The all-flat plan. -/
def flat : (c : KTree t) → KMix c
  | .param k => .param k
  | .lit b => .lit b
  | .bin o a b => .bin o (flat a) (flat b)
  | .call j a b => .call j (flat a) (flat b)

end KMix

end Silmaril.Wasm.Wax.Full.Decompile.Param
