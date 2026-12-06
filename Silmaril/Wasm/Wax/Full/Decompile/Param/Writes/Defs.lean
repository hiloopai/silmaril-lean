module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs

@[expose] public section

/-! # Local writes: statements and value-preserving writes

Production validation records the locals an instruction initializes: `checkSeq` returns
`(out, xs ++ xs', k)`, and a `local.set k` or `local.tee k` contributes `xs = [k]`. A write
therefore changes the result of `checkSeq`, even when the local was already initialized, so it
does not satisfy the `check` equation of `Reifies` or `ReifiesP`. The relations below expose the
written locals `ws` explicitly (`withWrites`) instead of hiding them.

The context update `C.initLocals [k]` is the identity on an initialized local (proved as
`initLocals_self`). The context in the equations below is therefore unchanged, and that is a
theorem about production, not an assumption.

`ReifiesW C code nt ws x pre w` is `ReifiesP` with the written locals `ws` recorded.
`ReifiesS C code ws x pre w` says that `code` is a **statement**: it leaves the operand stack and
the context unchanged and folds to one work-stack entry `(x, 0)` that produces no value. It
converts to the statements `pre` followed by the statement expression `w`.

**Ordering: a structural fold barrier.** A statement's work-stack entry has arity 0.
Production's `takeArgs` stops at the first entry whose arity is not 1, so a later instruction
never takes a statement, or any entry pushed before it, as an operand (`takeArgs_stmt`). The
fold therefore keeps the statement and everything before it as separate forest elements, in
source order. Within a statement, the operand's prefix `pre` is emitted before the statement
expression and is kept in full. These are facts about the fold and conversion structure only.
Nothing here states that reads and writes keep their meaning, or that the output preserves
the semantics of the input.

**Scope.** Writes are covered for locals that are already initialized (`⟨.set, num t⟩`), which
includes every parameter and declared numeric local. A `local.tee` is covered at the top of a
value (`reifiesW_tee`), as the operand of a `local.set`, as the final value of a body
(`forest_seq`), and inside expressions through the `reifiesW_*` operand combinators
(`Writes.Thms`), which append the operands' writes in operand order. A block or `if` body's
writes are checked by production's `localsOk` and are not recorded for the structured
instruction itself. `ReifiesP` and its lemmas are unchanged. These are decompiler
claims about production validation, the fold and conversion only. They make no claim about
semantic equivalence, text or bytes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile

/-- Record the written locals `ws` in a production validation result. -/
def withWrites (ws : List Nat) (r : Option (List CValType × List Nat × Nat)) :
    Option (List CValType × List Nat × Nat) :=
  r.map fun r => (r.1, ws ++ r.2.1, r.2.2)

/-- `code` decompiles as a value of type `nt` that writes the locals `ws`. The stack gains
`nt`, the context is unchanged, and conversion gives the prefix `pre` then the expression `w`. -/
structure ReifiesW (C : Context) (code : List Silmaril.Wasm.Instr) (nt : Silmaril.Wasm.NumType)
    (ws : List Nat) (x : Fold.Term) (pre : List (Wax.Full.Instr Loc)) (w : Wax.Full.Instr Loc) :
    Prop where
  check : ∀ (S : List CValType) (g : Option (List CValType)) (rest : List Silmaril.Wasm.Instr),
    checkSeq atomC tyOkC C S false g (code ++ rest) =
      withWrites ws (checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest)
  fold : ∀ (S : List CValType) (stk : List Fold.Entry) (rest : List Silmaril.Wasm.Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (code ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num nt], false⟩ ((x, 1) :: stk) rest
  conv : ∀ (tys : List Silmaril.Wasm.SubType) (d : Nat), Convert.term tys d x = .ok (pre, w, [])
  noParams : Convert.hasParams w = false

/-- `code` decompiles, in context `C`, as a statement that writes the locals `ws`: the stack and
context are unchanged, the fold pushes `(x, 0)`, and conversion gives `pre` then `w`. -/
structure ReifiesS (C : Context) (code : List Silmaril.Wasm.Instr) (ws : List Nat)
    (x : Fold.Term) (pre : List (Wax.Full.Instr Loc)) (w : Wax.Full.Instr Loc) : Prop where
  check : ∀ (S : List CValType) (g : Option (List CValType)) (rest : List Silmaril.Wasm.Instr),
    checkSeq atomC tyOkC C S false g (code ++ rest) =
      withWrites ws (checkSeq atomC tyOkC C S false g rest)
  fold : ∀ (S : List CValType) (stk : List Fold.Entry) (rest : List Silmaril.Wasm.Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (code ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S, false⟩ ((x, 0) :: stk) rest
  conv : ∀ (tys : List Silmaril.Wasm.SubType) (d : Nat), Convert.term tys d x = .ok (pre, w, [])

/-- One statement: its code, written locals, fold tree, prefix and statement expression. -/
structure ReifiedS (C : Context) where
  code : List Silmaril.Wasm.Instr
  ws : List Nat
  term : Fold.Term
  pre : List (Wax.Full.Instr Loc)
  wax : Wax.Full.Instr Loc
  ok : ReifiesS C code ws term pre wax

/-- One operand with recorded writes: its code, type, written locals, fold tree, prefix and
expression. -/
structure ReifiedW (C : Context) where
  code : List Silmaril.Wasm.Instr
  nt : Silmaril.Wasm.NumType
  ws : List Nat
  term : Fold.Term
  pre : List (Wax.Full.Instr Loc)
  wax : Wax.Full.Instr Loc
  ok : ReifiesW C code nt ws term pre wax

/-- The converted operands of a list of operands with writes. -/
def ReifiedW.convs {C : Context} (as : List (ReifiedW C)) : List Convert.Conv :=
  as.map fun a => (a.pre, a.wax, [])

/-- Production's Wax statement for `local.set k`: `x_k = w`. -/
def setWax (k : Nat) (w : Wax.Full.Instr Loc) : Wax.Full.Instr Loc :=
  Convert.mk (.set (Convert.ident (Convert.localName k)) none w)

/-- Production's Wax expression for `local.tee k`: a `tee` of `x_k` with operand `w`. -/
def teeWax (k : Nat) (w : Wax.Full.Instr Loc) : Wax.Full.Instr Loc :=
  Convert.mk (.tee (Convert.ident (Convert.localName k)) w)

end Silmaril.Wasm.Wax.Full.Decompile.Param
