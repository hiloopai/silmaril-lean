module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs

@[expose] public section

/-! # Modules whose bodies write locals before their value

A function of the `WTrees` profile is a function of the declared-locals `ETree` profile
(`EFnL`) with a list of **write statements** before its body. Each write `(k, e)` is
`local.set k` of the tree `e`. The body is the code of every write in order, then the value tree.

Production decompiles such a body as:
* the declarations of the declared locals;
* for each write, in order, the statements of its tree's prefix and then `x_k = w`;
* the statements of the value.

`decompile_wtreesModL` (`WTrees.Thms`) proves this for production `Convert.decompile`, and
`wtreesModL_valid` gives `ModuleValid`. Both are structural claims about production validation,
the typed fold and conversion. They make no claim about semantic preservation, text or bytes.

Only locals that are already initialized are written. Every parameter and declared numeric
local is `⟨.set, num t⟩` in the body context, so the context is unchanged after each write
(`initLocals_self`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A function: its signature, its declared numeric locals, its writes `(k, e)` in order, and its
value. -/
structure WFnL where
  sig : NumSig
  locals : List Silmaril.Wasm.NumType
  sets : List (Nat × ETree)
  body : ETree

/-- The code of one write `(k, e)`: the tree, then `local.set k`. -/
def setCode (w : Nat × ETree) : List Silmaril.Wasm.Instr :=
  w.2.code ++ [.localSet ⟨Convert.idx w.1⟩]

/-- The statements of one write `(k, e)`: the tree's prefix, then `x_k = w`. -/
def setStmts (w : Nat × ETree) : List (Instr Loc) := w.2.pw.1 ++ [setWax w.1 w.2.pw.2]

/-- The body code: every write in order, then the value. -/
def WFnL.code (f : WFnL) : List Silmaril.Wasm.Instr := f.sets.flatMap setCode ++ f.body.code

/-- The body statements: every write's statements in order, then the value's. -/
def WFnL.stmts (f : WFnL) : List (Instr Loc) := f.sets.flatMap setStmts ++ f.body.stmts

/-- The function without its writes, as an `EFnL`. -/
def WFnL.toE (f : WFnL) : EFnL := ⟨f.sig, f.locals, f.body⟩

/-- The signatures of the functions, in order. -/
def wfnSigsL (fs : List (String × WFnL)) : List NumSig := fs.map fun p => p.2.sig

/-- Every function has fewer than `2 ^ 32` parameters and declared locals together. -/
def wlocalsBoundedL (fs : List (String × WFnL)) : Prop :=
  ∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32

instance (fs : List (String × WFnL)) : Decidable (wlocalsBoundedL fs) :=
  inferInstanceAs (Decidable (∀ p ∈ fs, p.2.sig.1.length + p.2.locals.length < 2 ^ 32))

/-- A write `(k, e)` is well typed when local `k` exists, by the partition `localTy?`, and `e`
has its type. -/
def setOk (ps ls : List Silmaril.Wasm.NumType) (sigs : List NumSig) (w : Nat × ETree) : Bool :=
  match localTy? ps ls w.1 with
  | some t => w.2.ty? (ps ++ ls) sigs == some t
  | none => false

/-- Every write is well typed and every value has its function's result type. -/
def wtypesOkL (fs : List (String × WFnL)) : Bool :=
  fs.all fun p =>
    p.2.sets.all (setOk p.2.sig.1 p.2.locals (wfnSigsL fs)) &&
      p.2.body.bodyTy? (p.2.sig.1 ++ p.2.locals) (wfnSigsL fs) == some p.2.sig.2

/-- The module: one type per function, then the functions (function `i` of type `i`, with its
declared locals and its write-then-value body), exported in order. -/
def wtreesModL (fs : List (String × WFnL)) : Silmaril.Wasm.Module :=
  { types := fs.map fun p => sigRec p.2.sig
    funcs := fs.zipIdx.map fun (p, i) =>
      Silmaril.Wasm.Func.mk ⟨Convert.idx i⟩ (p.2.locals.map Silmaril.Wasm.ValType.num) p.2.code
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

/-- The expected field of function `i`, exported as `name`: the declarations of its declared
locals, then its body's statements. -/
def wtreeFnFieldL (i : Nat) (f : WFnL) (name : String) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName i)) (some (Convert.ident (Convert.typeName i)))
    (some (sigFuncType f.sig)) (none, declsOf f.sig.1.length f.locals ++ f.stmts)
    [Convert.stringAttr "export" name])

/-- The expected AST of `wtreesModL fs`. -/
def wtreesAstL (fs : List (String × WFnL)) : Module Loc :=
  fs.zipIdx.map (fun (p, i) => sigTypeField i p.2.sig) ++
    fs.zipIdx.map fun (p, i) => wtreeFnFieldL i p.2 p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param
