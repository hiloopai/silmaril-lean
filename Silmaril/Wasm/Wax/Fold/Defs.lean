module

public import Silmaril.Wasm.Modules

@[expose] public section

/-! # Folded terms and flat instruction sequences

Wax writes a WebAssembly computation as nested expressions ("each Wax construct maps
directly onto Wasm instructions", and `x + y` is `local.get x; local.get y; i32.add`), and
the WAT folded form `(i32.add (local.get $x) (local.get $y))` is the same tree. Lowering a
tree emits its operands' code and then its own instruction, i.e. its postfix (reverse
Polish) form.

This file defines that correspondence for any operator type with an input arity `ins` and
an output arity `outs` (an instruction consumes `ins` operands and leaves `outs` values):

* `Tree`: an operator applied to the terms producing its operands;
* `Tree.WF`: each node has exactly `ins op` operands, each producing exactly one value
  (statement-like nodes, with `outs ≠ 1`, may appear only at the top level of a forest);
* `flatten`/`flattenForest`: the postfix instruction sequence;
* `decode`: the shift-reduce reading of a sequence back into a forest;
* `Stackable`: an independent, stack-height characterization of the sequences that are
  flattenings of well-formed forests.

The theorems (`Silmaril.Wasm.Wax.Fold.Thms`) show that `flattenForest` is injective on
well-formed forests with `decode` as its inverse, and that its image is exactly
`Stackable`. `wasmArity` instantiates the operator type with Core instructions.
-/

namespace Silmaril.Wasm.Wax.Fold

/-- A folded term: an operator applied to the terms producing its operands. -/
inductive Tree (α : Type) where
  | node (op : α) (args : List (Tree α))
  deriving Repr

variable {α : Type}

def Tree.op : Tree α → α
  | .node op _ => op

/-- An arity: operands consumed and values produced by an operator. -/
structure Arity (α : Type) where
  ins : α → Nat
  outs : α → Nat

mutual
/-- Postfix flattening: the operands' sequences, then the operator. -/
def flatten : Tree α → List α
  | .node op args => flattenForest args ++ [op]

/-- A forest flattens tree by tree. -/
def flattenForest : List (Tree α) → List α
  | [] => []
  | t :: ts => flatten t ++ flattenForest ts
end

mutual
/-- Well-formedness: `ins op` operands, each a well-formed single-value term. -/
inductive Tree.WF (A : Arity α) : Tree α → Prop where
  | node {op : α} {args : List (Tree α)} (len : args.length = A.ins op)
      (hargs : ArgsWF A args) : Tree.WF A (.node op args)

/-- Operands: well-formed and producing exactly one value each. -/
inductive ArgsWF (A : Arity α) : List (Tree α) → Prop where
  | nil : ArgsWF A []
  | cons {t : Tree α} {ts : List (Tree α)} (ht : Tree.WF A t) (hv : A.outs t.op = 1)
      (hts : ArgsWF A ts) : ArgsWF A (t :: ts)
end

/-- A forest of well-formed terms (statements and values alike). -/
def ForestWF (A : Arity α) (ts : List (Tree α)) : Prop := ∀ t ∈ ts, Tree.WF A t

/-- The number of single-value terms on top of a decoding stack (top first). -/
def topValues (A : Arity α) : List (Tree α) → Nat
  | [] => 0
  | t :: st => if A.outs t.op = 1 then topValues A st + 1 else 0

/-- Shift-reduce decoding: an operator takes its operands from the top of the stack of
completed terms (top first), all of which must be single-valued. -/
def decodeAux (A : Arity α) : List α → List (Tree α) → Option (List (Tree α))
  | [], st => some st.reverse
  | x :: xs, st =>
    if A.ins x ≤ topValues A st then
      decodeAux A xs (.node x (st.take (A.ins x)).reverse :: st.drop (A.ins x))
    else none

/-- Decode a flat sequence into a forest. -/
def decode (A : Arity α) (xs : List α) : Option (List (Tree α)) := decodeAux A xs []

/-- Stack-height check: `d` counts the single values available on top; an operator needs
`ins` of them; it leaves one more if it produces one value, else hides them all. -/
def stackable (A : Arity α) : List α → Nat → Bool
  | [], _ => true
  | x :: xs, d => A.ins x ≤ d && stackable A xs (if A.outs x = 1 then d - A.ins x + 1 else 0)

/-- The sequences that a well-formed forest flattens to. -/
def Stackable (A : Arity α) (xs : List α) : Prop := stackable A xs 0 = true

/-! ## Core instructions

Operand and result counts of the Core instructions that the Wax lowering emits, given the
parameter and result counts of the module's functions (`funcs`) and the arities of the
current labels (`labels`, innermost first). Instructions outside that set get `(0, 0)`.
Structured instructions are single operators here: their bodies are part of the operator.
-/

/-- Signature counts available to `wasmArity`. -/
structure SigCtx where
  /-- `(params, results)` of each function, by function index. -/
  funcs : List (Nat × Nat) := []
  /-- Field counts of struct types and array/other types (0), by type index. -/
  structFields : List Nat := []
  /-- The result count of the current function (`return` consumes it). -/
  results : Nat := 0

open Silmaril.Wasm in
/-- `(operands, results)` of a Core instruction in the Wax image. -/
def wasmCounts (ctx : SigCtx) : Wasm.Instr → Nat × Nat
  | .nop | .unreachable | .br _ => (0, 0)
  | .return_ => (ctx.results, 0)
  | .drop => (1, 0)
  | .select _ => (3, 1)
  | .block bt _ | .loop bt _ => (0, if bt == .empty then 0 else 1)
  | .if_ bt _ _ => (1, if bt == .empty then 0 else 1)
  | .brIf _ => (1, 0)
  | .brTable _ _ => (1, 0)
  | .brOnNull _ => (1, 1)
  | .brOnNonNull _ => (1, 0)
  | .brOnCast _ _ _ | .brOnCastFail _ _ _ => (1, 1)
  | .call f => (ctx.funcs.getD f.toNat (0, 0))
  | .returnCall f => ((ctx.funcs.getD f.toNat (0, 0)).1, 0)
  | .localGet _ | .globalGet _ => (0, 1)
  | .localSet _ | .globalSet _ => (1, 0)
  | .localTee _ => (1, 1)
  | .refNull _ => (0, 1)
  | .refIsNull | .refAsNonNull | .refTest _ | .refCast _ | .refI31 | .i31Get _ => (1, 1)
  | .refEq => (2, 1)
  | .structNew t => (ctx.structFields.getD t.toNat 0, 1)
  | .structNewDefault _ => (0, 1)
  | .structGet _ _ _ => (1, 1)
  | .structSet _ _ => (2, 0)
  | .arrayNew _ => (2, 1)
  | .arrayNewDefault _ => (1, 1)
  | .arrayNewFixed _ n => (n.val, 1)
  | .arrayGet _ _ => (2, 1)
  | .arraySet _ => (3, 0)
  | .arrayLen => (1, 1)
  | .intConst _ _ | .floatConst _ _ => (0, 1)
  | .intUnOp _ _ | .intTestOp _ _ | .floatUnOp _ _ | .convert _ => (1, 1)
  | .intBinOp _ _ | .intRelOp _ _ | .floatBinOp _ _ | .floatRelOp _ _ => (2, 1)
  | _ => (0, 0)

/-- The arity of Core instructions in the Wax image. -/
def wasmArity (ctx : SigCtx) : Arity Wasm.Instr :=
  ⟨fun i => (wasmCounts ctx i).1, fun i => (wasmCounts ctx i).2⟩

/-- The signature counts of a module (for the function whose result count is `results`). -/
def SigCtx.ofModule (w : Silmaril.Wasm.Module) (results : Nat) : SigCtx :=
  let types := w.typeDefinitions
  let sig (t : TypeIdx) : Nat × Nat := match types[t.toNat]? with
    | some ⟨_, _, CompositeType.func ft⟩ => (ft.params.length, ft.results.length)
    | _ => (0, 0)
  { funcs := w.functionTypes.map sig
    structFields := types.map fun st => match st.body with
      | .struct fs => fs.length
      | _ => 0
    results := results }

/-- Every instruction sequence of a body, nested bodies included, is `Stackable`. -/
def deepStackable (ctx : SigCtx) (body : List Silmaril.Wasm.Instr) : Bool :=
  stackable (wasmArity ctx) body 0 && body.attach.all fun ⟨i, _⟩ => instrOk i
where
  instrOk : Silmaril.Wasm.Instr → Bool
    | .block _ b | .loop _ b => stackable (wasmArity ctx) b 0 && b.attach.all fun ⟨i, _⟩ => instrOk i
    | .if_ _ t e => stackable (wasmArity ctx) t 0 && stackable (wasmArity ctx) e 0 &&
        t.attach.all (fun ⟨i, _⟩ => instrOk i) && e.attach.all (fun ⟨i, _⟩ => instrOk i)
    | _ => true

/-- Every function body of a module, nested bodies included, is the flattening of a
well-formed forest (checked with `stackable`). -/
def moduleStackable (w : Silmaril.Wasm.Module) : Bool :=
  let types := w.typeDefinitions
  w.funcs.all fun f =>
    let results := match types[f.type.toNat]? with
      | some ⟨_, _, CompositeType.func ft⟩ => ft.results.length
      | _ => 0
    deepStackable (SigCtx.ofModule w results) f.body

end Silmaril.Wasm.Wax.Fold
