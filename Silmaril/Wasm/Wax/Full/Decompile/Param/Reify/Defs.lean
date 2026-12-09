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
def reifiedCallWax {C : Context} (f : Silmaril.Wasm.FuncIdx) (as : List (Reified C)) :
    Wax.Full.Instr Loc :=
  Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
    (as.map (·.wax)))

/-! ## Statement prefixes

`ReifiesP C code nt x pre w` is `Reifies` with a statement prefix: validation and fold are as
for `Reifies`, but conversion gives the statements `pre`, to be emitted first, and then the
expression `w`. `Reifies` is the case `pre = []`.

The prefix functions state production's `Convert.assemble` cut explicitly.

* **Two operands, no folding hazard** (`binPre`, `binArg`): when the second operand has a
  non-empty prefix, the first operand becomes a statement after its own prefix, followed by the
  second's prefix, and is read back through a hole. Otherwise only the first operand's prefix is
  emitted, and both operands stay explicit.
* **One operand under a folding hazard** (`unPre`, `unArg`): when the operand's expression is
  `Convert.foldable`, it becomes a statement after its prefix and is read back through a hole.
  Otherwise it stays explicit. -/

/-- `code` decompiles, in context `C`, as the statements `pre` followed by one operand of numeric
type `nt` with fold tree `x` and Wax expression `w`. -/
structure ReifiesP (C : Context) (code : List Silmaril.Wasm.Instr) (nt : Silmaril.Wasm.NumType)
    (x : Fold.Term) (pre : List (Wax.Full.Instr Loc)) (w : Wax.Full.Instr Loc) : Prop where
  check : ∀ (S : List CValType) (g : Option (List CValType)) (rest : List Silmaril.Wasm.Instr),
    checkSeq atomC tyOkC C S false g (code ++ rest) =
      checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest
  fold : ∀ (S : List CValType) (stk : List Fold.Entry) (rest : List Silmaril.Wasm.Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (code ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num nt], false⟩ ((x, 1) :: stk) rest
  conv : ∀ (tys : List Silmaril.Wasm.SubType) (d : Nat), Convert.term tys d x = .ok (pre, w, [])
  noParams : Convert.hasParams w = false

/-! ### The general cut

For converted operands `cs` (each a prefix, an expression and label uses), `lastPre cs` is the
index of the last operand with a non-empty prefix, or 0. Under a folding hazard (`haz`), the
cut moves past every operand when an operand from `lastPre` on is `Convert.foldable`. The
operands before the cut become statements, each after its own prefix, followed by the prefix of
the first kept operand. The node's operands are one hole per hoisted operand, then the kept
expressions. This is what production's `Convert.assemble` computes when there are no hole
operands, no bodies, full capacity, no block parameters and no label uses (`assemble_cut`). -/

/-- The index of the last operand with a non-empty prefix, or 0. -/
def lastPre (cs : List Convert.Conv) : Nat :=
  ((cs.zipIdx.filter fun ((p, _, _), _) => !p.isEmpty).getLast?.map (·.2)).getD 0

/-- Where production cuts the operands: at `lastPre`, or past all of them under a folding hazard
with a foldable kept operand. -/
def cutAt (haz : Bool) (cs : List Convert.Conv) : Nat :=
  if haz && (cs.drop (lastPre cs)).any (fun (_, e, _) => Convert.foldable e) then cs.length
  else lastPre cs

/-- The statements emitted before the node: each hoisted operand after its prefix, then the
first kept operand's prefix. -/
def cutPre (haz : Bool) (cs : List Convert.Conv) : List (Wax.Full.Instr Loc) :=
  (cs.take (cutAt haz cs)).flatMap (fun (p, e, _) => p ++ [e]) ++
    (((cs.drop (cutAt haz cs)).head?.map (·.1)).getD [])

/-- The node's operands: a hole for each hoisted operand, then the kept expressions. -/
def cutOps (haz : Bool) (cs : List Convert.Conv) : List (Wax.Full.Instr Loc) :=
  List.replicate (cs.take (cutAt haz cs)).length Convert.hole ++
    (cs.drop (cutAt haz cs)).map (·.2.1)

/-- One operand with a statement prefix: its code, numeric type, fold tree, prefix and Wax
expression. -/
structure ReifiedP (C : Context) where
  code : List Silmaril.Wasm.Instr
  nt : Silmaril.Wasm.NumType
  term : Fold.Term
  pre : List (Wax.Full.Instr Loc)
  wax : Wax.Full.Instr Loc
  ok : ReifiesP C code nt term pre wax

/-- The converted operands of a list of prefixed operands. -/
def ReifiedP.convs {C : Context} (as : List (ReifiedP C)) : List Convert.Conv :=
  as.map fun a => (a.pre, a.wax, [])

/-- The prefix of a two-operand node without a folding hazard. -/
def binPre (pa : List (Wax.Full.Instr Loc)) (wa : Wax.Full.Instr Loc)
    (pb : List (Wax.Full.Instr Loc)) : List (Wax.Full.Instr Loc) :=
  if pb = [] then pa else pa ++ [wa] ++ pb

/-- The first explicit operand of such a node: `wa`, or a hole once it has become a statement. -/
def binArg (wa : Wax.Full.Instr Loc) (pb : List (Wax.Full.Instr Loc)) : Wax.Full.Instr Loc :=
  if pb = [] then wa else Convert.hole

/-- The prefix of a one-operand node with a folding hazard. -/
def unPre (p : List (Wax.Full.Instr Loc)) (w : Wax.Full.Instr Loc) : List (Wax.Full.Instr Loc) :=
  if Convert.foldable w then p ++ [w] else p

/-- The explicit operand of such a node: `w`, or a hole once it has become a statement. -/
def unArg (w : Wax.Full.Instr Loc) : Wax.Full.Instr Loc :=
  if Convert.foldable w then Convert.hole else w

end Silmaril.Wasm.Wax.Full.Decompile.Param
