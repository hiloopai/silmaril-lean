module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

set_option linter.unusedSimpArgs false

namespace Silmaril.Wasm.Wax.Full.Elab.Proofs

public section

open Silmaril.Wasm.Wax.Full.Elab

theorem seqWithStep_plain
    (recur : Instr Loc → ElabM TypedInstr)
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (n k : Nat) (j : Instr Loc) (out : Array TypedInstr) (stack : Array Cell) (poly : Bool)
    (env : ModuleEnv) (σ σ' : State) (j' : TypedInstr)
    (hcount : countHoles j = 0)
    (hargs : statementArgs stack.size j.desc = 0)
    (hprepared : σ.holes = [] ∧ σ.blockArgs = #[])
    (htrail : trailing = none)
    (hrec : recur j env {σ with reachable := !poly} = .ok (j', σ'))
    (hclear : σ'.holes = [] ∧ σ'.blockArgs = #[]) :
    seqWithStep recur trailing n k j out stack poly env σ =
      .ok ((out.push j', (stackAfter j.desc j'.info.cells σ'.reachable stack poly).1,
        (stackAfter j.desc j'.info.cells σ'.reachable stack poly).2), σ') := by
  simp_all [seqWithStep, Array.extract_eq_self_of_le]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
    StateT.pure, Except.pure]
  rw [hrec]
  simp only [hclear.1, ↓reduceIte]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, pure,
    ReaderT.pure, StateT.pure]
  cases σ' <;> simp_all [bind, StateT.lift, StateT.get, StateT.map, StateT.bind,
    ReaderT.bind, StateT.pure, ReaderT.pure, Except.bind, pure, Except.pure]
  rfl

end

end Silmaril.Wasm.Wax.Full.Elab.Proofs
