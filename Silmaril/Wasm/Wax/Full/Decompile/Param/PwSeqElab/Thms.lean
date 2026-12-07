module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab

@[expose] public section

/-! # Parameter writes, then the value: the production function body, elaborated and lowered

These cover the body of a parameter-write function: statements `js ++ [i]`, where `js` are writes
`x_k = v` related to `ws` (`OpTree.SetShaped`) and `i` is the value, shaped as `e`. All
locations are arbitrary.

* `seqWith_pw`: **the statement sequencer.** Production `seqWith (elabWith (configWith fr cd))`
  returns:
  * the typed writes `pwTypedSets ws js c`, then the typed value;
  * the value's cell as the only stack entry;
  * a reachable end.

  The store grows by `pwLeaves ws + e.leaves` cells, with `StoreInv` over the whole region.
* `elabFuncWith_pw`: **the function.** `Elab.run` of production `elabFuncWith` with parameters
  `x_0, x_1 : t` and result `t` returns `pwTypedSets ws js 3 ++ [e.typedAt i (3 + pwLeaves ws)]`.
  Cells 0–2 are the parameters and the result.
* `mapM_pw_code`: **the lowering.** From the function-entry state of `treeSign t`, production
  `lowerWith` maps the typed body to each write's `e.tcode t ++ [local.set $x_k]`, then the
  value's `e.tcode t`, and keeps the state. Its flattening is `pwTcode t ws e`. The typing facts
  come from `StoreInv` on the store the elaboration left (`typedInt_of_storeInv`). The writes
  must carry no hints (`PwSetReady`).
* `pwSetReady_of_reloc`: a statement relocation-equal to the decompiler's write is `PwSetReady`.

**Fuel.** Each write's value needs `depth ≤ 99997` to elaborate (`set`, then check position)
and `depth < 99999` to lower. The value needs `e.depth ≤ 99999`. Each step is one more unit of
the fixed production fuel `100000`.

**Not covered here:** the module driver and `Task.lowerPw`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **The statement sequencer on the writes, then the value.** -/
theorem seqWith_pw (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ (fun w j => w.2.SetShaped w.1 j) ws js)
    (hdw : ∀ w ∈ ws, w.2.depth ≤ 99997) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith (configWith fr cd)) (js ++ [i]) tr).run env).run s =
        .ok ((pwTypedSets ws js s.store.nodes.size ++
            [e.typedAt i (s.store.nodes.size + pwLeaves ws)],
          #[e.cell (s.store.nodes.size + pwLeaves ws)], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + pwLeaves ws + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab.seqWith_pw fr cd env t hjs hdw hsh hd tr s hs
    hds

/-- **The production function elaboration** of a parameter-write body. -/
theorem elabFuncWith_pw (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ (fun w j => w.2.SetShaped w.1 j) ws js)
    (hdw : ∀ w ∈ ws, w.2.depth ≤ 99997)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hd : e.depth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (js ++ [i]) loc none) =
        .ok (pwTypedSets ws js 3 ++ [e.typedAt i (3 + pwLeaves ws)], st) ∧
      st.nodes.size = 3 + pwLeaves ws + e.leaves ∧
      StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab.elabFuncWith_pw fr cd fenv t hjs hdw hsh hd loc
    x0 x1 hx0 hx1

/-- **Lowering the typed body**: each write's code and `local.set $x_k`, then the value's. -/
theorem mapM_pw_code (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) {ws : List (Fin 2 × OpTree)} {js : List (Instr Loc)}
    (hjs : List.Forall₂ PwSetReady ws js) (hdw : ∀ w ∈ ws, w.2.depth < 99999)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (hnh : e.NoHints i)
    (hd : e.depth < Lower.dispatchFuel) (base c : Nat) (hbc : base ≤ c)
    (hinv : StoreInv S base ⟨Convert.numType (.int t), none⟩)
    (hsize : c + pwLeaves ws + e.leaves ≤ S.nodes.size) :
    (((pwTypedSets ws js c ++ [e.typedAt i (c + pwLeaves ws)]).mapM
        (Lower.lowerWith lanes)).run ⟨S, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ws.map (fun w => w.2.tcode t ++ [.localSet (.id (Convert.localName w.1.val))]) ++
          [e.tcode t], Fragment.lowerEntry none (treeSign t).params) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab.mapM_pw_code lanes S info t hjs hdw hsh hnh hd
    base c hbc hinv hsize

/-- A `PwSetReady` write is `SetShaped`. -/
theorem PwSetReady.setShaped {w : Fin 2 × OpTree} {j : Instr Loc} (h : PwSetReady w j) :
    w.2.SetShaped w.1 j :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSeqElab.setReady_setShaped h

/-- A statement relocation-equal to the decompiler's write is `PwSetReady`. -/
theorem pwSetReady_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (w : Fin 2 × OpTree)
    (he : w.2.NoRot) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((GStmt.setTree w.1.val w.2).toB.wax t)) :
    PwSetReady w j :=
  setShaped_of_reloc l t w.1 w.2 he j h

end Silmaril.Wasm.Wax.Full.Decompile.Param
