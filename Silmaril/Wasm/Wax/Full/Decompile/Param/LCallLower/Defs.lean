module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallAst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs

@[expose] public section

/-! # Production lowering of the `LCall` module: definitions

The located `LCall` module is the `KTrees` located module `ktreesAstAt` with the function bodies
replaced: `ktreesAstAt` reads a function's width and name from the profile list and takes its
body from the location record. So the merged, body-independent driver stages of `KTreesLower*`
apply unchanged to `ktreesAstAt (mK ms) T0 T1 Ls`, for any `MFn` list `ms`.

* `mK ms`: the `KFn` list with the widths and names of `ms` (the tree is never read).
* `MFnLowers C E i m name L`: **the per-function success equation**, as `KFnLowers` but with the
  `MFn` output `mfnLowered i m name` (declared locals included). Production elaboration of the
  located body in `E` without globals returns some typed body and store, and production
  `lowerFuncWith` on them returns exactly `mfnLowered i m name`.
* `LCBodiesOk fs Ls`: each located body relocates (`Loc.dummy`) to the relocation of `lcWax f`.
* `LCFnBody C E f L`: **the per-function body obligation**. Production elaboration of the
  located body returns some typed body, and production `lowerWith` on it, from the production
  entry state, returns code flattening to exactly `lcTcode f` with exactly the declared locals
  allocated (`locLocals f.t f.nl`). It is a statement about elaboration and typed-body
  lowering of one function, not a `lowerModule` equality.
* `Task.lcFnBodies fs`: `LCFnBody` for every function at every location record a module equal
  to `lcAst fs` up to locations can have. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The `KFn` profile with the widths and names of `ms`. -/
def mK (ms : List (String × MFn)) : List (String × KFn) :=
  ms.map fun p => (p.1, ⟨p.2.t, .param 0⟩)

/-- **The per-function success equation**, with the `MFn` output. -/
def MFnLowers (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (m : MFn) (name : String)
    (L : KFnLocs) : Prop :=
  match (kfnAt i ⟨m.t, .param 0⟩ name L).desc with
  | .func n typ (some s) (label, body) attrs =>
    ∃ typed store,
      Elab.run { E with globals := [] }
        (Elab.elabFuncWith C.cfg (s.params.map (·.desc)) s.results body L.field label) =
        .ok (typed, store) ∧
      Lower.lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ n typ
        (some s) typed attrs label = .ok (mfnLowered i m name)
  | _ => False

/-- Each located body relocates to the relocation of its function's statements. -/
def LCBodiesOk (fs : List (String × LCFn)) (Ls : List KFnLocs) : Prop :=
  ∀ x ∈ fs.zip Ls, relocInstrs Loc.dummy x.2.body = relocInstrs Loc.dummy (lcWax x.1.2)

/-- **The per-function body obligation**: elaboration, then typed-body lowering from the
production entry state, give exactly `lcTcode f` with the declared locals allocated. -/
def LCFnBody (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (f : LCFn) (L : KFnLocs) : Prop :=
  ∃ typed store cs st,
    Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int f.t)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int f.t))]
        [Convert.numType (.int f.t)] L.body L.field none) = .ok (typed, store) ∧
    ((typed.mapM (Lower.lowerWith C.lanes)).run
      ⟨store, { C.info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none
        [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int f.t)), L.p0⟩,
         ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int f.t)), L.p1⟩]) =
      .ok (cs, st) ∧
    cs.flatten = lcTcode f ∧ st.allocated.reverse = locLocals f.t f.nl

/-- `LCFnBody` for every function, at every location record of a module equal to `lcAst fs` up
to locations, in the driver's own context and environment. -/
def Task.lcFnBodies (fs : List (String × LCFn)) : Prop :=
  ∀ T0 T1 Ls, Ls.length = fs.length → LCBodiesOk fs Ls →
    ∀ x ∈ fs.zip Ls, LCFnBody (kFieldCtxAt (mK (lcFns fs)) T0 T1 Ls)
      (kEnvAt (mK (lcFns fs)) T0 T1 Ls) x.1.2 x.2

end Silmaril.Wasm.Wax.Full.Decompile.Param
