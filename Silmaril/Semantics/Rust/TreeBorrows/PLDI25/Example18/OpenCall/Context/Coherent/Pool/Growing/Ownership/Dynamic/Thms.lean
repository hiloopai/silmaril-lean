module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Step
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic

open OpenCall (Program ScalarRel overwrite)
open Entry.Interleaved.FinitePools
open Entry.Interleaved.FinitePools.Fork
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)

variable {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {assigned : Assignment}
variable {plans : List Plan} {t s t' : Example18.Pool} {i : Nat} {target source : Program}

/-- Match the physical fork and install the child plan and its private blocks at the actual append index. -/
theorem fork_step (held : WithPlans rel view owners assigned plans t s) {parent child : Plan}
    {spawned : List Source.Expr} (found : plans[i]? = some (.fork parent child))
    (actual : Fork.Step target t i spawned t') :
    let fresh := t.threads.length
    let tail := Plan.discard (.val [.poison]) parent
    let back := replaceAndAppend s i (tail.thread false) s.state [child.code false]
    spawned = [child.code true] ∧ Fork.Step source s i [child.code false] back ∧
      WithPlans rel view owners (split assigned i fresh child.transfer)
        (plans.set i tail ++ [child]) t' back :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.fork_step
    held found actual

/-- A selected store consumes its current private root and supplies the restored world and exact foreign frame. -/
theorem store_step (held : WithPlans rel view owners assigned plans t s) {tail : Plan}
    {block : Block} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    {spawned : List Source.Expr} (found : plans[i]? = some (.store block tag value tail))
    (actual : Fork.Step target t i spawned t') :
    let heap := overwrite s.state (block, 0) value
    let back := s.replace i (tail.thread false) heap
    spawned = [] ∧ Concurrent.PoolSteps (Entry.Scheduled.Step source) s [i, i] back ∧
      WithPlans rel view owners assigned (plans.set i tail) t' back ∧
      LocalByte view assigned i block tag value back.state ∧
      SiblingFrame assigned i s.state back.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.store_step
    held found actual

/-- The installed memory-free peer takes an actual selection. -/
theorem spin_selected {program : Program} (table : SpinTable program) {p : Example18.Pool} {i : Nat}
    (found : p.threads[i]? = some (.inl spinCode)) : Fork.Step program p i [] p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.spin_selected
    table found

/-- Match each selection on the original growing pools and preserve all old ranks. -/
theorem selected_ranked (tableT : SpinTable target) (tableS : SpinTable source)
    {spawned : List Source.Expr}
    (r : Nat → Nat) (held : Related rel view owners assigned t s)
    (actual : Fork.Step target t i spawned t') :
    ∃ (n : Nat) (next : Assignment) (r' : Nat → Nat) (s' : Example18.Pool),
      n ≠ 0 ∧ Finite.Steps source s (List.replicate n i) s' ∧
      Related rel view owners next t' s' ∧ AssignmentStep assigned i t.threads.length spawned next ∧
      (∀ j, j < t.threads.length → r' j = r j) ∧
      (spawned ≠ [] → r' t.threads.length = 0) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.selected_ranked
    tableT tableS r held actual

/-- Match a finite physical schedule with the ownership assignment threaded through each selection. -/
theorem match_steps (tableT : SpinTable target) (tableS : SpinTable source)
    {last : Example18.Pool} {schedule : List Nat}
    (held : Related rel view owners assigned t s) (run : Finite.Steps target t schedule last) :
    ∃ js next s', MatchesSchedule schedule js ∧ Finite.Steps source s js s' ∧
      Related rel view owners next last s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.match_steps
    tableT tableS held run

/-- Use the existing fair-round matcher with successor ownership witnesses and the original schedule indices. -/
theorem match_rounds (tableT : SpinTable target) (tableS : SpinTable source)
    (held : Related rel view owners assigned t s) (r : Nat → Nat)
    (run : Fair.Run target t) (fair : run.Fair) :
    ∃ matched : Fair.Run source s, matched.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, ∃ current, Related rel view owners current (run.pool (index n)) (matched.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (matched.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.match_rounds
    tableT tableS held r run fair

/-- Safety, returned values and fair divergence for the certified assignment-changing plans. -/
theorem adequacy (tableT : SpinTable target) (tableS : SpinTable source)
    (held : Related rel view owners assigned t s) : Adequacy target source Eq t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.adequacy
    tableT tableS held

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
