module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry

@[expose] public section

/-! # Production function elaboration of rotation-free operator-tree bodies

This closes the function entry over the dispatcher results of `OpTreeElab` and
`OpTreeElabInt`.

* `elabFuncWith_noRot`: for every rotation-free tree `e` with `e.depth ≤ 99999` (the fuel is
  `dispatchFuel = 100000`), production
  `Elab.run fenv (elabFuncWith cfg [(x_0, vt), (x_1, vt)] [vt] [e.wax] loc none)`, with
  `vt = numType (int t)`, returns exactly `[e.typed 3]` together with some store. This holds
  for every `cfg` and `fenv`. Cells 0 and 1 are the parameters, cell 2 is the result, and the
  tree's cells start at 3.
* `elabFuncWithBody_tree`: the body continuation, from any state where the parameters are
  typed, the store is downward-linked, and the result cell is typed.
* `seqWith_tree` and `seqWith_single`: one `seqWith` iteration on a statement with no holes, no
  block arguments, not trailing-classified (so the check modes are never consulted), not
  stack-polymorphic and not inline. `holeEvents_wax_noHole`: `e.wax` has no hole.

**Not covered:** `rotl`/`rotr`, which are method calls through the call lanes; locations other
than `Loc.dummy` inside `e.wax`; agreement with the driver's `funcStep` arguments (those come
from `funcSigOf`); lowering of the typed tree; and `Task.lowerTree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

theorem holeEvents_wax_noHole (e : OpTree) (he : OpTree.NoRot e) :
    (holeEvents e.wax).filter (·.1) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.holeEvents_wax_noHole
    e he

theorem seqWith_single (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (env : ModuleEnv) (s s' : State) (j' : TypedInstr) (c : Cell)
    (hh : (holeEvents j).filter (·.1) = []) (hargs : statementArgs 0 j.desc = 0)
    (htr : classifyTrailing j.desc = false) (hpoly : stackPolymorphic j.desc = false)
    (hinl : inlineStatement j.desc = false)
    (hj : ((recur j).run env).run { s with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', s'))
    (hcells : j'.info.cells = #[c]) (hholes : s'.holes = []) (hba : s'.blockArgs = #[]) :
    ((seqWith recur [j] trailing).run env).run s =
      .ok (([j'], #[c], true),
        { s' with holes := s.holes, blockArgs := #[], locals := s.locals, seqUninit := s'.uninit,
                  uninit := s.uninit ++ s'.uninit.filter (· ∉ s.uninit) }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.seqWith_single
    recur j trailing env s s' j' c hh hargs htr hpoly hinl hj hcells hholes hba

theorem seqWith_tree (cfg : Config) (env : ModuleEnv) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s T) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith cfg) [e.wax] tr).run env).run s =
        .ok (([e.typed s.store.nodes.size], #[e.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size T ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.seqWith_tree
    cfg env T hT e he hd tr s hs hds

theorem elabFuncWithBody_tree (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (loc : Loc) (r : Cell) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ s', ((elabFuncWithBody cfg [Convert.numType (.int t)] [e.wax] loc none #[r]).run env).run
        s =
      .ok ([e.typed s.store.nodes.size], s') :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabFuncWithBody_tree
    cfg env t e he hd loc r s hs hds hr

theorem elabFuncWith_noRot (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (loc : Loc) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some (Convert.ident (Convert.localName 0)), Convert.numType (.int t)),
         (some (Convert.ident (Convert.localName 1)), Convert.numType (.int t))]
        [Convert.numType (.int t)] [e.wax] loc none) = .ok ([e.typed 3], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabFuncWith_noRot
    cfg fenv t e he hd loc

end Silmaril.Wasm.Wax.Full.Decompile.Param
