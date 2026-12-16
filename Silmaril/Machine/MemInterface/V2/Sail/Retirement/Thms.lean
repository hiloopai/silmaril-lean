module

public import Silmaril.Machine.MemInterface.V2.Sail.Retirement.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Effects
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Blocks
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Adequacy
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Retirement.Push

/-! # Successful bounded MachineIR execution via the Sail handlers

See [the contract](../Retirement.md) for the sequential fragment and source correspondence.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Retirement

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.Bir9 (Env Stmt)
open MachineIR (State Code checkedStep)

variable {m n : Process.Memory} {a k : Nat} {bs : List Byte} {v v' : Env} {st : Stmt}
  {code : Code} {s t : State} {x : Cursor} {es : List (XEvent Unit)} {u : Mem}
  {b : RaceLadder.Model} {p : RaceUB.Policy}

/-- Process reads include an independent whole-span permission check. -/
theorem read_iff : m.readBytes a k = some bs ↔
    m.Permitted .read a k ∧ readMem (heap m) a k = some bs :=
  Proofs.read_iff

/-- A successful process write changes exactly the Sail span. -/
theorem write_heap (h : m.writeBytes a bs = some n) : heap n = writeMem (heap m) a bs :=
  Proofs.write_heap h

/-- Every successful BIR statement is local or issues one whole data access. -/
theorem extract (h : st.run v = .ok v') : localOnly st ∨
    ∃ e, Effect v st e v' ∧ SCStep (heap v.mem) e (heap v'.mem) :=
  Proofs.extract h

/-- SC feasibility recovers the original BIR result, including its SSA slots. -/
theorem recover {e : XEvent Unit} {u : Mem} (eff : Effect v st e v')
    (mem : SCStep (heap v.mem) e u) : st.run v = .ok v' ∧ heap v'.mem = u :=
  Proofs.recover eff mem

/-- Lower any successful bounded run of a symbolic table. -/
theorem lower {k : Nat} (cov : symbolic code)
    (h : MachineIR.run (checkedStep code) k s = .ok (.ok t)) :
    ∃ es, RaceLadder.Runs .sc (program code) (.boundary k s) (.boundary 0 t)
      (heap s.memory) es (heap t.memory) :=
  Proofs.lower cov h

/-- The sequential interpreter has only one issuer. -/
theorem no_fault : ¬ RaceLadder.Fault b p (program code) x u :=
  Proofs.no_fault

/-- Successful Sail completion implies exact MachineIR success, even in a mixed table. -/
theorem lift (h : RaceLadder.Checked b p (program code) (.boundary k s) (.boundary 0 t)
    (heap s.memory) es u) : MachineIR.run (checkedStep code) k s = .ok (.ok t) ∧ u = heap t.memory :=
  Proofs.lift h

/-- The bounded interpreter and all three Sail machines have the same successful snapshots. -/
theorem run_iff (cov : symbolic code) :
    MachineIR.run (checkedStep code) k s = .ok (.ok t) ∧ u = heap t.memory ↔
      ∃ es, RaceLadder.Runs b (program code) (.boundary k s) (.boundary 0 t) (heap s.memory) es u :=
  Proofs.run_iff cov

/-- Write/write and full conflict policies preserve the same completing outcomes. -/
theorem checked_iff (cov : symbolic code) :
    MachineIR.run (checkedStep code) k s = .ok (.ok t) ∧ u = heap t.memory ↔
      ∃ es, RaceLadder.Checked b p (program code) (.boundary k s) (.boundary 0 t) (heap s.memory) es u :=
  (run_iff (b := b) cov).trans
    (exists_congr fun _ => (RaceLadder.checked_iff_of_no_fault no_fault).symm)

/-- Lexical SSA evaluation coincides with completing runs under each Sail base. -/
theorem ssa_iff (table : MachineIR.Table) (cov : symbolic (MachineIR.lookup table))
    (env : Isotope.LambdaSSA.Semantics.Env MachineIR.SSA.Datum) (head : env 0 = .atom (.state s)) :
    Isotope.LambdaSSA.Semantics.Tm.Eval MachineIR.SSA.instr env (MachineIR.SSA.program table k)
      () (.inl (.atom (.state t))) () ↔
      ∃ es, RaceLadder.Runs b (program (MachineIR.lookup table)) (.boundary k s) (.boundary 0 t)
        (heap s.memory) es (heap t.memory) :=
  Proofs.ssa_iff table cov env head

/-- Krishnaswami's typed λ_iter export reads back to the lexical SSA program. -/
theorem iter_iff (Γ : _root_.SSA.Ctx MachineIR.Iter.sig) (table : MachineIR.Table)
    (cov : symbolic (MachineIR.lookup table))
    (env : Isotope.LambdaSSA.Semantics.Env MachineIR.SSA.Datum) (head : env 0 = .atom (.state s)) :
    (∃ tm, MachineIR.Iter.readback (MachineIR.Iter.program Γ table k) = some tm ∧
      Isotope.LambdaSSA.Semantics.Tm.Eval MachineIR.SSA.instr env tm () (.inl (.atom (.state t))) ()) ↔
      ∃ es, RaceLadder.Runs b (program (MachineIR.lookup table)) (.boundary k s) (.boundary 0 t)
        (heap s.memory) es (heap t.memory) := by
  simp only [MachineIR.Iter.program_readback, Option.some.injEq, exists_eq_left']
  exact ssa_iff table cov env head

/-- A validated PUSH issues one eight-byte store into initially absent backing. -/
theorem push_example (b : RaceLadder.Model) :
    ∃ t, MachineIR.checkedStep (MachineIR.lookup pushTable) pushState = .ok (.ok t) ∧
      RaceLadder.Runs b (program (MachineIR.lookup pushTable)) (.boundary 1 pushState)
        (.boundary 0 t) (heap pushState.memory) [.store () 16 pushed] (heap t.memory) ∧
      t.cpu.core.read .rsp = 16 ∧ heap t.memory 16 = some 7 :=
  Proofs.push_example b

end Silmaril.Machine.MemInterface.V2.Sail.Retirement
