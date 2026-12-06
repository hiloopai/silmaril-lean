module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs

@[expose] public section

/-! # Numeric-signature modules with declared locals and arbitrary bodies

The module shape shared by the `ETree`-based profiles:
* one type per function;
* function `i` of type `i`, with declared numeric locals;
* every function exported in order.

A function (`BFn`) carries its body as data: its code, its expected fold forest and its expected
statements. A profile instantiates these from its trees. Its module theorem then follows from
facts about each body alone: production validation succeeds, the fold gives the forest, and the
forest converts to the statements (the generic module theorem in
`Proofs/.../ParamBodies.lean`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A function: its signature, its declared numeric locals, its body code, the fold forest
expected of the body, and the statements expected of that forest. -/
structure BFn where
  sig : NumSig
  locals : List Silmaril.Wasm.NumType
  code : List Silmaril.Wasm.Instr
  terms : List Fold.Term
  stmts : List (Instr Loc)

/-- The signatures of the functions, in order. -/
def bfnSigs (fs : List (String × BFn)) : List NumSig := fs.map fun p => p.2.sig

/-- The module: one type per function, then the functions (function `i` of type `i`, with its
declared locals and its body code), exported in order. -/
def bfnMod (fs : List (String × BFn)) : Silmaril.Wasm.Module :=
  { types := fs.map fun p => sigRec p.2.sig
    funcs := fs.zipIdx.map fun (p, i) =>
      Silmaril.Wasm.Func.mk ⟨Convert.idx i⟩ (p.2.locals.map Silmaril.Wasm.ValType.num) p.2.code
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

/-- The expected field of function `i`, exported as `name`: the declarations of its declared
locals, then its statements. -/
def bfnField (i : Nat) (f : BFn) (name : String) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName i)) (some (Convert.ident (Convert.typeName i)))
    (some (sigFuncType f.sig)) (none, declsOf f.sig.1.length f.locals ++ f.stmts)
    [Convert.stringAttr "export" name])

/-- The expected AST of `bfnMod fs`. -/
def bfnAst (fs : List (String × BFn)) : Module Loc :=
  fs.zipIdx.map (fun (p, i) => sigTypeField i p.2.sig) ++
    fs.zipIdx.map fun (p, i) => bfnField i p.2 p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param
