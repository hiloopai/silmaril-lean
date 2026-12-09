module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWat.Defs

@[expose] public section

/-! # Wax's `.plain` WAT text of multi-function modules with declared locals

This is the WAT side of #9867's multi-function model `multiLowered fs`. It has:
* the two type fields `$t_0 = (i32, i32) → i32` and `$t_1 = (i64, i64) → i64`;
* function `i`, named `$f_i`, using its width's type, with parameters `$x_0`, `$x_1` and `nl`
  declared locals `$x_2, …, $x_{nl+1}`, exported under its name.

`KTreesWatModule` reads back the case where every function has no declared locals and a `KTree`
body. `BodyWat` reads back one function with declared locals. This file joins the two.

* `mWords`: the flat words of a body instruction. These are `straightWords` extended with
  `call x` and `local.set x`.
* `MBody nf f C`: what the read-back needs of function `f`'s body, in a module of `nf`
  functions:
  * `bounded`: the local index space is a `u32` space;
  * `flat`: every instruction prints as one flat line at depth `1`. This includes `FlatAt`'s
    width condition, a sufficient bound for the production printer's margin `78`;
  * `fixed`: production pre-layout leaves the body unchanged;
  * `ne`: the body is non-empty;
  * `hints`: the body's tokens contribute no type hint;
  * `read`: production `Source.expr?` reads the body's tokens as `C`, in every context whose
    locals are `x_0, …, x_{nl+1}` and whose functions are `f_0, …, f_{nf-1}`.
* `mLocalItems f`: the printed `(local $x_k T)` items.
* `mFnLines`, `multiWatLines`, `multiWatText`: the printed text. The local items are laid out
  by the printer's own `Wat.fillLines 1`.
* `mFnHead`, `mLocalTrees`, `mFnTree`, `multiDoc`: the bracketed document the reader produces.
* `klmfn nl f`: the instance family. A `KTree` function with `nl` declared locals and body
  `f.2.tcode`. `klmfn 0 f` is #9867's `kmfn f`.
* `ktreesLocals fs` and `ktreesLocalsMod fs`: a list of `KTree` functions, each with its own number
  of declared locals, as `MFn`s, and its Core module. With no declared locals the Core module is
  `ktreesMod`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- Flat words of a body instruction: `straightWords`, extended with `call x` and
`local.set x`. -/
def mWords : Target.TInstr → List String
  | .call x => ["call", Wat.idx x]
  | .localSet x => ["local.set", Wat.idx x]
  | i => straightWords i

/-- **The body interface**: what the read-back needs of function `f`'s body `f.body` with Core
code `C`, in a module of `nf` functions. -/
structure MBody (nf : Nat) (f : MFn) (C : List Silmaril.Wasm.Instr) : Prop where
  bounded : 2 + f.nl < 2 ^ 32
  flat : ∀ i ∈ f.body, FlatAt 1 i (mWords i)
  fixed : BodyFixed f.body
  ne : f.body ≠ []
  hints : ∀ R : IdCtx, Source.syntaxTypeHints R (flatAtoms mWords f.body) = []
  read : ∀ I : IdCtx, I.locals = localNames (2 + f.nl) → I.funcs = kFuncNames nf →
    (Source.expr? I (flatAtoms mWords f.body)).map Subtype.val = some C

/-- The declared locals' printed items `(local $x_k T)`. -/
def mLocalItems (f : MFn) : List String :=
  (locLocals f.t f.nl).map fun (n, t) => Wat.paren ("local" :: Wat.optId n ++ [Wat.valType t])

/-- Function `i`'s lines: head, signature, declared locals, one line per body instruction,
`)`. -/
def mFnLines (i : Nat) (f : MFn) (name : String) : List Wat.Line :=
  Wat.funcHeadLines 0 ("func" :: Wat.optId (some (Convert.funcName i)) ++ Wat.exportToks [name] ++
      ((kTypeUse f.t).1.map fun x => [Wat.paren ["type", Wat.idx x]]).getD [])
    (Wat.sigItems (kTypeUse f.t)) ++
  Wat.fillLines 1 (mLocalItems f) ++
  f.body.map (fun ins => (⟨1, flatText (mWords ins)⟩ : Wat.Line)) ++ [⟨0, ")"⟩]

/-- All lines of the module. -/
def multiWatLines (fs : List (String × MFn)) : List Wat.Line :=
  kTypeLines .i32 ++ kTypeLines .i64 ++ fs.zipIdx.flatMap fun (p, i) => mFnLines i p.2 p.1

/-- The module text: every line followed by a newline, as `renderModule` joins them. -/
def multiWatText (fs : List (String × MFn)) : String :=
  String.join ((multiWatLines fs).map fun l => l.render ++ "\n")

/-- Function `i`'s items before its declared locals. -/
def mFnHead (i : Nat) (f : MFn) (name : String) : List SExp :=
  [.atom (.sym "func"), .atom (.id (Convert.funcName i)),
    listOf [.atom (.sym "export"), .atom (.str name.toUTF8.data.toList)],
    listOf [.atom (.sym "type"), .atom (.id (Convert.typeName (tyNum f.t)))],
    listOf [.atom (.sym "param"), .atom (.id (Convert.localName 0)), .atom (.sym (typeWord f.t))],
    listOf [.atom (.sym "param"), .atom (.id (Convert.localName 1)), .atom (.sym (typeWord f.t))],
    listOf [.atom (.sym "result"), .atom (.sym (typeWord f.t))]]

/-- Function `f`'s declared-local trees `(local $x_k T)`, `k = 2, …, nl + 1`. -/
def mLocalTrees (f : MFn) : List SExp :=
  (List.range f.nl).map fun j => dLocalTree f.t (2 + j)

/-- Function `i`'s field. -/
def mFnTree (i : Nat) (f : MFn) (name : String) : SExp :=
  listOf (mFnHead i f name ++ mLocalTrees f ++ flatAtoms mWords f.body)

/-- The document: both type fields, then every function in index order. -/
def multiDoc (fs : List (String × MFn)) : SExp :=
  doc (kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => mFnTree i p.2 p.1)

/-- A `KTree` function with `nl` declared locals: width `f.1`, body `f.2.tcode`. -/
def klmfn (nl : Nat) (f : KFn) : MFn := ⟨f.1, nl, f.2.tcode⟩

/-- `KTree` functions, each with its own number of declared locals, as `MFn`s. -/
def ktreesLocals (fs : List (String × Nat × KFn)) : List (String × MFn) :=
  fs.map fun p => (p.1, klmfn p.2.1 p.2.2)

/-- Their Core module: `ktreesMod`'s types and exports, function `i` with `nl` locals of its
width and body `f.2.code`. -/
def ktreesLocalsMod (fs : List (String × Nat × KFn)) : Silmaril.Wasm.Module :=
  { types := [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]
    funcs := fs.map fun p => Silmaril.Wasm.Func.mk (tyIdx p.2.2.1)
      (List.replicate p.2.1 (.num (.int p.2.2.1))) p.2.2.2.code
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

end Silmaril.Wasm.Wax.Full.Decompile.Param
