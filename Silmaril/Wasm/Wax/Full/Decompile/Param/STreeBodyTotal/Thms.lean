module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.Elab
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.Lower

/-! # All-depth production bodies for the canonical `i32` `STree` shell

The elaboration proof follows `nestDepth`. Binary operands, the receiver and argument of a
rotation, a block body, and an `if` condition and branches are strictly smaller. Checking a
declared-result `if` synthesizes the same instruction and checks its result; the induction
allows that synthesis call at equal depth. `elabBudget_sTree` checks the actual fallback at
`elabBudget i = 4 * nestDepth i + 2`, the budget used when the initial dispatcher fuel runs out.

For lowering, `Lower.Total.lowerAt_lanesWith` transfers the structural proof at `e.depth + 2`
to the production entry point. Both body equations are stated directly at production entry
points, with the exact state and store facts used by the located shell driver. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The production synthesis and check dispatchers elaborate a shaped body at any depth. -/
theorem elabWith_sTree_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩)
    (hd : StoreDesc s.store) (hr : s.reachable = true) (hba : s.blockArgs = #[]) :
    STreeRuns (elabWith (configWith fr false) i) env s (e.typedAt i s.store.nodes.size) e.cells ∧
      (e.isNest = true →
        STreeRuns (elabCheckedWith (configWith fr false) ⟨Convert.numType (.int .i32), none⟩ i)
          env s (e.typedAt i s.store.nodes.size) e.cells) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.elabAt_sTree fr env hsh dispatchFuel s hs hd hr hba

/-- The production syntax-derived fallback suffices in synthesis and check position. -/
theorem elabBudget_sTree (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩)
    (hd : StoreDesc s.store) (hr : s.reachable = true) (hba : s.blockArgs = #[]) :
    STreeRuns (elabFuel (configWith fr false) (elabBudget i) i) env s
      (e.typedAt i s.store.nodes.size) e.cells ∧
      (e.isNest = true → STreeRuns (elabCheckedFuel (configWith fr false) (elabBudget i)
        ⟨Convert.numType (.int .i32), none⟩ i) env s (e.typedAt i s.store.nodes.size) e.cells) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.elabAt_sTree fr env hsh 0 s hs hd hr hba

/-- The production singleton sequence gives the exact typed body, result cell and store frame. -/
theorem seqWith_sTree_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : e.Shaped i) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hd : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith (configWith fr false)) [i]
        (some (⟨Convert.numType (.int .i32), none⟩, elabCheckedWith (configWith fr false)))).run
          env).run s =
        .ok (([e.typedAt i s.store.nodes.size], #[e.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + e.cells ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.seqWith_sTree_total fr env hsh s hs hd

/-- Production lowering emits the exact singleton body and preserves the function entry state. -/
theorem mapM_lowerWith_sTree_entry_total (L : Lower.GC.LEnv) (T : Typing)
    {e : STree} {ti : TypedInstr} (hty : STree.LowTyped T e ti) :
    (([ti].mapM (Lower.lowerWith (Lower.lanesWith L))).run T).run
        (Fragment.lowerEntry none (treeSign .i32).params) =
      .ok ([stTcode e], Fragment.lowerEntry none (treeSign .i32).params) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal.mapM_lowerWith_sTree_entry_total L T hty

end Silmaril.Wasm.Wax.Full.Decompile.Param
