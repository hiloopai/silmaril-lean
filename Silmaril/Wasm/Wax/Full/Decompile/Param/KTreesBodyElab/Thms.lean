module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesBodyElab

/-! # Production elaboration of located `KTree` bodies with direct calls

This is per-body elaboration for `Task.lowerKTrees`, on the literal-free fragment (`KTree.Plain`:
parameters, infix operators, the rotations `a.rotl(b)` / `a.rotr(b)`, and direct calls). Every statement is about production
`Elab.elabAt` / `elabFuncWith` under `Elab.configWith fr false`, for every `fr`, the driver's
`funcRefsOf m false` included.

**The dispatcher** (`KTree.elabAt_shaped`). Take a tree `c` of width `t` and an instruction `i`
that is `c.wax` up to locations and hints (`KTree.Shaped`). Assume:
* every call target `j` that `callsOk ws` admits has `env.functions.lookup f_j = some (kSig t)`;
* `c.elabDepth ≤ n`;
* both parameters are typed locals (`LocalsTyped`);
* no local is named `f_j`;
* the store is downward-linked.

Then production `elabAt` at fuel `n + 1` returns exactly `c.typedAt i size`, where `size` is the
store size on entry. The state changes in its store only, and the new store:
* has `size + c.cellCount` nodes;
* satisfies `StoreInv _ size (kVal t)`: links stay in the new region, and every root there holds
  `kVal t`, so `Store.get` of every new cell is `kVal t` (`find_bounds`);
* agrees with the old store below `size`.

An infix node merges its operand cells exactly as in #9003. A rotation is claimed by the numeric
methods lane (`elabAt_rot`): the control lane declines it, and `Methods.elabMethod` elaborates the
receiver and the argument and merges their cells with `checkInt`, as an integer infix operator
does. A call node checks both arguments, which changes nothing because their cells already hold
`kVal t`. It then makes one fresh result cell after both arguments' cells (`KTree.cell`).

**The function entry** (`KTree.elabFuncWith_shaped`). `Elab.run` of production `elabFuncWith`
with parameters `x_0, x_1 : T` (identifiers at any locations), result `[T]` and body `[i]` returns
`[c.typedAt i 3]` together with a store `st`:
* cells 0 and 1 are the parameters and cell 2 is the result; all three are roots holding
  `kVal t`;
* `st` has `3 + c.cellCount` nodes and satisfies `StoreInv st 3 (kVal t)`.

**The driver's per-function premise** (`kfnElabs`, `kfnElabs_all`). In `kEnvAt fs T0 T1 Ls`
(#9192), function `i`'s located field satisfies `KFnElabs`. That is the elaboration half of
`KFnLowers` (#9208), with the same `match`. The typed body and store are exactly those above, for
the body's single instruction `ib` (`L.body = [ib]`). The premises are:
* `Ls.length = fs.length`;
* `BodiesOk fs Ls`, the parser's located bodies;
* `callsOk fs = true`;
* for every tree, `Plain` and `elabDepth ≤ 99999`.

Production fuel is `Elab.dispatchFuel = 100000`, and the body is elaborated at that fuel. An infix
or rotation level costs one unit and a call level costs two (`KTree.elabDepth`).

**Located bodies.** `KTree.shaped_of_reloc` turns `relocInstr l i = relocInstr l c.wax` into
`c.Shaped i`. `KTree.relocInstr_dummy_wax` says `c.wax` is fixed by relocation to `Loc.dummy`, so
`BodiesOk`'s `relocInstrs Loc.dummy L.body = [c.wax]` gives a shaped body. A call's `targets` hint
is `none` after relocation too, so the calls lane's hint check passes.

**Not covered.** Literal leaves, lowering of the typed body (`lowerFuncWith`, the other half of
`KFnLowers`), and whether the fuel bound is necessary. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

variable {t : Silmaril.Wasm.IntType}

theorem KTree.cell_range (c : KTree t) (k : Nat) : k ≤ c.cell k ∧ c.cell k < k + c.cellCount :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.cell_range c k

theorem KTree.typedAt_cells {c : KTree t} {i : Instr Loc} (h : c.Shaped i) (k : Nat) :
    (c.typedAt i k).info.cells = #[c.cell k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.typedAt_cells h k

theorem KTree.shaped_of_reloc (l : Loc) (c : KTree t) (hp : c.Plain) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l c.wax) : c.Shaped i :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.shaped_of_reloc l c hp i h

theorem KTree.relocInstr_dummy_wax (c : KTree t) (hp : c.Plain) :
    relocInstr Loc.dummy c.wax = c.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.relocInstr_dummy_wax c hp

/-- A generated function name is never a parameter name. -/
theorem funcName_ne_localName (j k : Nat) : Convert.funcName j ≠ Convert.localName k :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.funcName_ne_localName j k

/-- **The driver's signature lookup**: `f_j` has signature `kSig t` when function `j` has width
`t`. -/
theorem kEnvAt_lookup (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)
    (hlen : Ls.length = fs.length) (j : Nat) (t : Silmaril.Wasm.IntType)
    (h : (fs.map (·.2.1))[j]? = some t) :
    ({ kEnvAt fs T0 T1 Ls with globals := [] } : ModuleEnv).functions.lookup
      (Convert.funcName j) = some (kSig t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.kEnvAt_lookup fs T0 T1 Ls hlen j t h

/-- **A rotation** `a.rotl(b)` / `a.rotr(b)` on operands settled at an integer `T`: the numeric
methods lane's node, with the operand cells merged. -/
theorem elabAt_rot (fr : List (String × String × Bool)) (n : Nat) (ia ib : Instr Loc) (m : Ident)
    (finfo : Loc) (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Cell) (T : IValType)
    (hm : m.desc = "rotl" ∨ m.desc = "rotr") (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt (configWith fr false) n ia).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta1 : s1.store.get ca = .valtype T)
    (hb : ((elabAt (configWith fr false) n ib).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype T) (htb : s2.store.get cb = .valtype T) :
    ((elabAt (configWith fr false) (n + 1)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.structGet a' m) ⟨#[], finfo⟩ {}) [b']) ⟨#[ca], finfo⟩ {},
        { s2 with store := s2.store.merge ca cb (.valtype T) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.elabAt_rot fr n ia ib m finfo fhints info
    hints env s s1 s2 a' b' ca cb T hm hT ha hca hta1 hb hcb hta htb

/-- **The dispatcher on a located literal-free tree.** -/
theorem KTree.elabAt_shaped (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) :
    ∀ n, c.elabDepth ≤ n → ∀ s, LocalsTyped s (kVal t) → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', ((elabAt (configWith fr false) (n + 1) i).run env).run s =
          .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + c.cellCount ∧
        StoreInv st' s.store.nodes.size (kVal t) ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.elabAt_shaped fr env ws hsig hsh hc

/-- **The function entry** on a located literal-free tree. -/
theorem KTree.elabFuncWith_shaped (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true)
    (hd : c.elabDepth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([c.typedAt i 3], st) ∧
      st.nodes.size = 3 + c.cellCount ∧ StoreInv st 3 (kVal t) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal t))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.elabFuncWith_shaped fr fenv ws hsig hsh hc
    hd loc x0 x1 hx0 hx1

/-- **Function `i`'s located field elaborates** in the driver's environment `kEnvAt`. -/
theorem kfnElabs (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs) (hcalls : f.2.callsOk (fs.map (·.2.1)) = true)
    (hp : f.2.Plain) (hd : f.2.elabDepth ≤ 99999)
    (hbody : relocInstrs Loc.dummy L.body = [f.2.wax]) :
    ∃ ib st, L.body = [ib] ∧ f.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) i f name L [f.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + f.2.cellCount ∧ StoreInv st 3 (kVal f.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal f.1))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.kfnElabs fr fs T0 T1 Ls hlen i f name L
    hcalls hp hd hbody

/-- **Every function field elaborates**, in the shape the driver's per-function premise
quantifies over (`∀ y ∈ fs.zipIdx.zip Ls`). -/
theorem kfnElabs_all (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (hB : BodiesOk fs Ls)
    (hcalls : callsOk fs = true) (hp : ∀ p ∈ fs, p.2.2.Plain)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999) :
    ∀ y ∈ fs.zipIdx.zip Ls, ∃ ib st, y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2
        [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.kfnElabs_all fr fs T0 T1 Ls hlen hB hcalls
    hp hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
