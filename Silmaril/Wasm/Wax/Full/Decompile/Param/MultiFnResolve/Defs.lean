module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocShellResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs

@[expose] public section

/-! # Resolution of multi-function modules with direct calls

This is the multi-function generalization of the declared-local shell (`LocShellResolve`, #9831),
in the module layout of `KTreesResolve`: the two type fields `$t_0 = (i32, i32) → i32` and
`$t_1 = (i64, i64) → i64`, then the functions in index order. Function `i` is named `$f_i`. It
uses its width's type with parameters `$x_0`, `$x_1`, has `nl` declared locals of its type,
has an **arbitrary** lowered body, and is exported under its name.

* `MFn`: a function's width `t`, number `nl` of declared locals, and lowered body.
* `mfnLowered i f name` and `multiLowered fs`: the lowered field and module.
* `PlainNodeC i`: a `PlainNodeL` node, a constant, or a direct `call`.
* `ResolvesBodyC nf n body bb`: `ResolvesBodyL` with calls. Under locals `dSpace n` **and**
  functions `fnSpace nf`, `Resolve.instrs` turns `body` into `bb`.
* `multiPayload fs R` and `multiMod fs C`: the resolved payload and the Core module, given each
  function's resolved body `R f` and Core code `C f`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A function: its width, its number of declared locals, and its lowered body. -/
structure MFn where
  t : Silmaril.Wasm.IntType
  nl : Nat
  body : List Target.TInstr

/-- The lowered field of function `i`, exported as `name`. -/
def mfnLowered (i : Nat) (f : MFn) (name : String) : Target.Text.ModuleField :=
  .func (some (Convert.funcName i))
    (some (.id (Convert.typeName (tyNum f.t))), some { params := #[(some (Convert.localName 0),
      tval f.t), (some (Convert.localName 1), tval f.t)], results := #[tval f.t] })
    (locLocals f.t f.nl) f.body [name] none

/-- The lowered module: both type fields, then every function in index order. -/
def multiLowered (fs : List (String × MFn)) : Target.Text.Module :=
  { name := none
    fields := ktypeField .i32 :: ktypeField .i64 ::
      fs.zipIdx.map fun (p, i) => mfnLowered i p.2 p.1 }

/-- A plain node, a constant, or a direct call. -/
def PlainNodeC : Target.TInstr → Prop
  | .localGet _ | .localSet _ | .localTee _ | .binOp _ | .block none _ _ | .if none _ _ _
  | .const _ | .call _ => True
  | _ => False

/-- **The body invariant with calls**: locals `dSpace n`, functions `fnSpace nf`. -/
structure ResolvesBodyC (nf n : Nat) (body : List Target.TInstr) (bb : List Target.BInstr) :
    Prop where
  sugar : SugarExpand.instrs body = body
  check : SugarExpand.checkInstrs body = .ok ()
  resolve : ∀ (env : Resolve.Env) (ls : Resolve.Labels) (st : Resolve.TypeUses),
    env.locals = (dSpace n).toArray → env.funcs = fnSpace nf →
      (Resolve.instrs env ls body).run st = .ok (bb, st)
  detach : ∀ k, ∃ k', Target.detachList bb k = (bb, k', [])
  plain : ∀ i ∈ Target.preorderList body, PlainNodeC i

/-- The resolved type group of a width. -/
def mgroup (t : Silmaril.Wasm.IntType) : Target.BRecType :=
  #[(none, { typ := (.func { params := #[(none, bval t), (none, bval t)], results := #[bval t] }),
             supertype := none, final := true, descriptor := none, describes := none })]

/-- The resolved payload, given each function's resolved body `R f`. -/
def multiPayload (fs : List (String × MFn)) (R : MFn → List Target.BInstr) : Target.Module where
  types := [mgroup .i32, mgroup .i64]
  functions := fs.map fun p => tyNum p.2.t
  exports := fs.zipIdx.map fun (p, i) => { name := p.1, kind := .func, index := i }
  code := fs.map fun p => { locals := List.replicate p.2.nl (bval p.2.t), body := R p.2 }

/-- The Wasm function of `f`, given its Core code. -/
def mfnFunc (f : MFn) (code : List Silmaril.Wasm.Instr) : Silmaril.Wasm.Func :=
  Silmaril.Wasm.Func.mk (tyIdx f.t) (List.replicate f.nl (.num (.int f.t))) code

/-- The Core module, given each function's Core code `C f`. -/
def multiMod (fs : List (String × MFn)) (C : MFn → List Silmaril.Wasm.Instr) :
    Silmaril.Wasm.Module :=
  { types := [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]
    funcs := fs.map fun p => mfnFunc p.2 (C p.2)
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

/-- A `KTree` function as a multi-function entry: no declared locals, body `c.tcode`. -/
def kmfn (f : KFn) : MFn := ⟨f.1, 0, f.2.tcode⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
