module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Defs
import Silmaril.Wasm.Wax.Full.Elab.Total.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Both operands of a shaped binary operator have smaller dispatcher measure. -/
theorem nestDepth_bin_lt (op : Located BinOp) (ia ib : Instr Loc)
    (info : Loc) (hints : Hints) :
    nestDepth ia < nestDepth (.mk (.binOp op ia ib) info hints) ∧
    nestDepth ib < nestDepth (.mk (.binOp op ia ib) info hints) := by
  simp only [nestDepth, descDepth]
  omega

/-- A rotation elaborates the method receiver and argument. The receiver is one level below the
`structGet` callee, which is itself one level below the call. -/
theorem nestDepth_rot_lt (m : Ident) (ia ib : Instr Loc) (finfo info : Loc)
    (fhints hints : Hints) :
    nestDepth ia < nestDepth (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints) ∧
    nestDepth ib < nestDepth (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints) := by
  simp only [nestDepth, descDepth, listDepth]
  omega

/-- The sole instruction in a shaped block's body has strictly smaller measure. -/
theorem nestDepth_blk_lt (ie : Instr Loc) (bl info : Loc) (hints : Hints) :
    nestDepth ie < nestDepth
      (.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ ⟨[ie], bl⟩) info hints) := by
  simp only [nestDepth, descDepth, blockDepth, listDepth]
  omega

/-- A shaped `if` decreases the measure in its condition and each of its two arms. -/
theorem nestDepth_ite_lt (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints) :
    let i := Instr.mk
      (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info hints
    nestDepth ic < nestDepth i ∧ nestDepth ia < nestDepth i ∧ nestDepth ib < nestDepth i := by
  simp only [nestDepth, descDepth, blockDepth, blockOptDepth, listDepth]
  omega

/-- The synthesis contract for any recursion supplied to the dispatcher step. -/
def ElabRun (env : ModuleEnv) (e : STree) (i : Instr Loc) (m : ElabM TypedInstr) : Prop :=
  ∀ s, LocalsTyped s ⟨Convert.numType (.int .i32), none⟩ →
    StoreDesc s.store → s.reachable = true → s.blockArgs = #[] →
    STreeRuns m env s (e.typedAt i s.store.nodes.size) e.cells

/-- The check-position contract, needed for trailing blocks and `if`s at the declared type. -/
def ElabCheckRun (env : ModuleEnv) (e : STree) (i : Instr Loc) (t : IValType)
    (m : ElabM TypedInstr) : Prop :=
  e.isNest = true → t = ⟨Convert.numType (.int .i32), none⟩ → ElabRun env e i m

/-- The two descriptor rules suffice at every initial fuel, including the production fallback. -/
theorem elabAt_of_steps {cfg : Config} {env : ModuleEnv}
    (hstep : ∀ {e : STree} {i : Instr Loc}, e.Shaped i → ∀ ei ec,
      (∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j < nestDepth i →
        ElabRun env f j (ei j)) →
      (∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j < nestDepth i →
        ∀ t, ElabCheckRun env f j t (ec t j)) →
      ElabRun env e i (elabDescWith cfg ei ec i))
    (hstepC : ∀ {e : STree} {i : Instr Loc}, e.Shaped i → ∀ ei ec,
      (∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j ≤ nestDepth i →
        ElabRun env f j (ei j)) →
      (∀ {f : STree} {j : Instr Loc}, f.Shaped j → nestDepth j < nestDepth i →
        ∀ t, ElabCheckRun env f j t (ec t j)) →
      ∀ t, ElabCheckRun env e i t (elabCheckedDescWith cfg ei ec t i))
    {e : STree} {i : Instr Loc} (hs : e.Shaped i) (n : Nat) :
    ElabRun env e i (elabAt cfg n i) ∧
      ∀ t, ElabCheckRun env e i t (elabCheckedAt cfg n t i) := by
  obtain ⟨hr, hrc⟩ := elabAt_induction (cfg := cfg) (μ := nestDepth)
    (S := fun j => ∃ f : STree, f.Shaped j)
    (R := fun j m => ∀ f : STree, f.Shaped j → ElabRun env f j m)
    (RC := fun j t m => ∀ f : STree, f.Shaped j → ElabCheckRun env f j t m)
    (fun _ _ => by omega)
    (fun _ _ ei ec hr hrc f hf =>
      hstep hf ei ec (fun h hlt => hr _ ⟨_, h⟩ hlt _ h)
        (fun h hlt t => hrc _ ⟨_, h⟩ hlt t _ h))
    (fun _ _ ei ec hr hrc t f hf =>
      hstepC hf ei ec (fun h hle => hr _ ⟨_, h⟩ hle _ h)
        (fun h hlt t' => hrc _ ⟨_, h⟩ hlt t' _ h) t)
    n i ⟨e, hs⟩
  exact ⟨hr e hs, fun t => hrc t e hs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal
