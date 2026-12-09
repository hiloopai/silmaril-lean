module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursor.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSource

@[expose] public section

/-! # Proofs: the folded spelling of `KTree` bodies

* `ftree_code`: the folded tree's postorder code is the tree's code.
* `structured_*`: no generated head is `block`, `loop`, `try_table` or `if`.
* `ftree_reads`: the cursor hypothesis `FTree.Reads` holds at every generated node, from the
  production `plain?` lemmas for `local.get`, `t.const`, the operators and `call $f_j`.
* `expr_ftree`: production `Source.expr?` reads the folded body as the tree's code.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFolded

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ftree_code {t : IntType} : ∀ c : KTree t, c.ftree.code = c.code
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp [KTree.ftree, FTree.code, FTree.codes, KTree.code, ftree_code a, ftree_code b]
  | .call j a b => by
    simp [KTree.ftree, FTree.code, FTree.codes, KTree.code, ftree_code a, ftree_code b]

theorem structured_constKw (t : IntType) : structuredHead (constKw t) = false := by
  cases t <;> rfl

theorem structured_opKeyword (t : IntType) (o : IntBinOp) :
    structuredHead (opKeyword t o) = false := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

/-- **`Reads` for every generated node**, under the parameters' locals, the function names
`kFuncNames n` with `n ≤ 2 ^ 32`, and calls below `n`. -/
theorem ftree_reads (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} :
    ∀ c : KTree t, c.callsBelow n = true → c.ftree.Reads I
  | .param k, _ => ⟨rfl, plain_leaf I h t k [], trivial⟩
  | .lit b, _ => ⟨structured_constKw t, plain_const I t b [], trivial⟩
  | .bin o a b, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    exact ⟨structured_opKeyword t o, plain_op I t o _,
      ftree_reads I h n hF hn a hc.1, ftree_reads I h n hF hn b hc.2, trivial⟩
  | .call j a b, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨rfl, KTreesSource.plain_call I n j hF hc.1.1 hn _,
      ftree_reads I h n hF hn a hc.1.2, ftree_reads I h n hF hn b hc.2, trivial⟩

/-- **The folded body read**: production `Source.expr?` reads `(… folded …)` as the code. -/
theorem expr_ftree (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} (c : KTree t)
    (hc : c.callsBelow n = true) :
    (Source.expr? I [c.ftree.sexp]).map Subtype.val = some c.code := by
  have := expr_ftrees I [c.ftree] ⟨ftree_reads I h n hF hn c hc, trivial⟩
  rw [show FTree.sexps [c.ftree] = [c.ftree.sexp] from rfl,
    show FTree.codes [c.ftree] = c.code by simp [FTree.codes, ftree_code]] at this
  exact this

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFolded
