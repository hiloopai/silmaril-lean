module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs

@[expose] public section

/-! # Reification: code that decompiles to one inline expression

`Reifies C code nt x w` says that, in the validation context `C`, the instruction sequence `code`
behaves as one inline operand of numeric type `nt`, one that needs no hoisting, for every production
stage of the decompiler:

* **validation** (`check`): for every stack `S`, goal `g` and continuation `rest`, production
  `checkSeq` on `code ++ rest` from `S` equals `checkSeq` on `rest` from `S ++ [nt]`, with the
  context unchanged and not in polymorphic mode;
* **fold** (`fold`): for every stack `S`, work stack `stk` and continuation `rest`, production
  `Fold.foldSeq Stack.oracle` on `code ++ rest` from `⟨C, S, false⟩` equals `foldSeq` on `rest`
  from `⟨C, S ++ [nt], false⟩`, with the single-value tree `(x, 1)` pushed on `stk`;
* **conversion** (`conv`): for every type list and depth, production `Convert.term` turns `x` into
  `w` with no statements to hoist and no label uses;
* **no block parameters** (`noParams`): `Convert.hasParams w = false`, so the expression can stay
  inline.

The quantified data (`S`, `g`, `rest`, `stk`, `tys`, `d`) are the production cursors that `code`
does not inspect. `CTree.code` satisfies the predicate in any context whose locals 0 and 1 have
the tree's type (`reifies_ctree`, in `Reify.Thms`), so the predicate is inhabited.

A `Reified C` bundles one such operand. `Reify.Thms` proves that a direct `call` to a function
with one numeric result, applied to reified operands of its parameter types, is itself
reified.

This is a guarantee about the decompiler's reconstruction: which stack values, fold tree and Wax
expression it produces. It says nothing about effects or run-time behaviour. A direct call can
have observable effects, and no semantic equivalence is claimed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile

/-- `code` decompiles, in context `C`, as one inline operand of numeric type `nt` that needs no
hoisting, with fold tree `x` and Wax expression `w`. -/
structure Reifies (C : Context) (code : List Silmaril.Wasm.Instr) (nt : Silmaril.Wasm.NumType)
    (x : Fold.Term) (w : Wax.Full.Instr Loc) : Prop where
  check : ∀ (S : List CValType) (g : Option (List CValType)) (rest : List Silmaril.Wasm.Instr),
    checkSeq atomC tyOkC C S false g (code ++ rest) =
      checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest
  fold : ∀ (S : List CValType) (stk : List Fold.Entry) (rest : List Silmaril.Wasm.Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (code ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num nt], false⟩ ((x, 1) :: stk) rest
  conv : ∀ (tys : List Silmaril.Wasm.SubType) (d : Nat), Convert.term tys d x = .ok ([], w, [])
  noParams : Convert.hasParams w = false

/-- One reified operand: its code, numeric type, fold tree and Wax expression. -/
structure Reified (C : Context) where
  code : List Silmaril.Wasm.Instr
  nt : Silmaril.Wasm.NumType
  term : Fold.Term
  wax : Wax.Full.Instr Loc
  ok : Reifies C code nt term wax

/-- The fold tree of a constant tree. -/
def CTree.term {t : Silmaril.Wasm.IntType} : CTree t → Fold.Term
  | .param k => .node (Fold.head (.localGet ⟨⟨k.val, by omega⟩⟩)) 0 [] []
  | .lit b => .node (Fold.head (.intConst t b)) 0 [] []
  | .bin o a b => .node (Fold.head (.intBinOp t o)) 0 [a.term, b.term] []

/-- The code of a direct call to `f` on operands `as`: the operands in order, then `call f`. -/
def callCode {C : Context} (f : Silmaril.Wasm.FuncIdx) (as : List (Reified C)) :
    List Silmaril.Wasm.Instr :=
  as.flatMap (·.code) ++ [.call f]

/-- The fold tree of that call. -/
def callTerm {C : Context} (f : Silmaril.Wasm.FuncIdx) (as : List (Reified C)) : Fold.Term :=
  .node (Fold.head (.call f)) 0 (as.map (·.term)) []

/-- Its Wax expression: `f_f(w₁, …, wₙ)`. -/
def callWax {C : Context} (f : Silmaril.Wasm.FuncIdx) (as : List (Reified C)) :
    Wax.Full.Instr Loc :=
  Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
    (as.map (·.wax)))

end Silmaril.Wasm.Wax.Full.Decompile.Param
