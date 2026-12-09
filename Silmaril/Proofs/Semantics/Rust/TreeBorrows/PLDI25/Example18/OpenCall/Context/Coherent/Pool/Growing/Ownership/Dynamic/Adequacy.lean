module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Step

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel)
open Example18.OpenCall.Context.Coherent.Pool.Growing (Adequacy register discard_selected)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)

variable {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {assigned : Assignment}
variable {t s : Example18.Pool} {target source : Program}

theorem source_covered {i : Nat} (held : Related rel view owners assigned t s)
    (active : activeAt s i) : activeAt t i := by
  obtain ⟨plans, held⟩ := held
  obtain ⟨e, lookup⟩ := active
  rw [held.sourceCode, List.getElem?_map] at lookup
  cases atPlan : plans[i]? with
  | none => simp [atPlan] at lookup
  | some plan =>
    have atTarget := (thread_at held atPlan).1
    have live : plan.thread false = .inl e :=
      Option.some.inj (by simpa only [atPlan, Option.map_some] using lookup)
    cases plan with
    | result v => cases v <;> cases live
    | spin | discard | store | fork => exact ⟨_, atTarget⟩

theorem selected_ranked (tableT : SpinTable target) (tableS : SpinTable source)
    {i : Nat} {t' : Example18.Pool} {spawned : List Source.Expr}
    (r : Nat → Nat) (held : Related rel view owners assigned t s)
    (actual : Step target t i spawned t') :
    ∃ (n : Nat) (next : Assignment) (r' : Nat → Nat) (s' : Example18.Pool),
      n ≠ 0 ∧ Finite.Steps source s (List.replicate n i) s' ∧
      Related rel view owners next t' s' ∧ AssignmentStep assigned i t.threads.length spawned next ∧
      (∀ j, j < t.threads.length → r' j = r j) ∧
      (spawned ≠ [] → r' t.threads.length = 0) := by
  classical
  obtain ⟨n, next, back, positive, steps, paired, change⟩ := selected tableT tableS held actual
  refine ⟨n, next, (if spawned = [] then r else register r t.threads.length 0),
    back, positive, steps, paired, change, ?_, ?_⟩
  · intro j old
    split <;> simp [register, Nat.ne_of_lt old]
  · intro birth
    simp [birth, register]

def simulation (rel : ScalarRel) (view : HeapletView) (owners : CallMap)
    (tableT : SpinTable target) (tableS : SpinTable source) : Fair.IndexedSimulation target source where
  related _ t s := ∃ assigned, Related rel view owners assigned t s
  active := fun ⟨_, held⟩ => source_covered held
  sourceGuard _ := True
  after := fun _ _ => trivial
  step := by
    intro r _ _ _ i _ ⟨assigned, held⟩ _ actual
    obtain ⟨n, next, ranks, back, positive, steps, paired, _, keeps, _⟩ :=
      selected_ranked tableT tableS r held actual
    refine ⟨n, ranks, back, steps, ⟨next, paired⟩, (fun zero => (positive zero).elim), ?_⟩
    intro j old omitted
    rw [keeps j old]
    refine ⟨Nat.le_refl _, ?_⟩
    rintro rfl
    exact (omitted (by simp [positive])).elim

theorem match_rounds (tableT : SpinTable target) (tableS : SpinTable source)
    (held : Related rel view owners assigned t s) (r : Nat → Nat)
    (run : Fair.Run target t) (fair : run.Fair) :
    ∃ matched : Fair.Run source s, matched.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, ∃ current, Related rel view owners current (run.pool (index n)) (matched.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (matched.schedule n) :=
  Fair.match_indexed_rounds (simulation rel view owners tableT tableS) (r := r) ⟨assigned, held⟩ trivial run fair

theorem match_steps (tableT : SpinTable target) (tableS : SpinTable source)
    {last : Example18.Pool} {schedule : List Nat}
    (held : Related rel view owners assigned t s) (run : Finite.Steps target t schedule last) :
    ∃ js next s', MatchesSchedule schedule js ∧ Finite.Steps source s js s' ∧
      Related rel view owners next last s' := by
  induction run generalizing s assigned with
  | refl => exact ⟨[], assigned, s, .nil, .refl, held⟩
  | cons edge _ ih =>
    obtain ⟨n, next, back, _, first, paired, _⟩ := selected tableT tableS held edge
    obtain ⟨js, later, final, aligned, rest, result⟩ := ih paired
    exact ⟨List.replicate n _ ++ js, later, final, .cons n aligned, Finite.append first rest, result⟩

private theorem ready (table : SpinTable target) (held : Related rel view owners assigned t s)
    {i : Nat} {e : Source.Expr} (lookup : t.threads[i]? = some (.inl e)) :
    ∃ spawned t', Step target t i spawned t' := by
  obtain ⟨plans, held⟩ := held
  obtain ⟨plan, found, code⟩ := lookup_plan held lookup
  have atT := (thread_at held found).1
  cases plan with
  | result v => cases v <;> cases code
  | spin => exact ⟨[], t, spin_selected table atT⟩
  | discard v tail => exact ⟨[], _, discard_selected (result := v) (tail := tail.code true) atT⟩
  | store b tag v tail => exact ⟨[], _, discard_selected (result := .val [.poison]) (tail := tail.code true) atT⟩
  | fork parent child => exact ⟨_, _, fork_selected atT⟩

private theorem returns (held : Related rel view owners assigned t s)
    {i : Nat} {v : Source.Result} (lookup : t.threads[i]? = some (.inr v)) :
    s.threads[i]? = some (.inr v) := by
  obtain ⟨plans, held⟩ := held
  obtain ⟨plan, found, code⟩ := lookup_plan held lookup
  cases plan with
  | result result =>
    cases result <;> cases code <;> exact (thread_at held found).2
  | spin | discard | store | fork => cases code

theorem adequacy (tableT : SpinTable target) (tableS : SpinTable source)
    (held : Related rel view owners assigned t s) : Adequacy target source Eq t s := by
  refine ⟨?_, ?_, ?_⟩
  · intro p js step i e found
    obtain ⟨_, _, _, _, _, paired⟩ := match_steps tableT tableS held step
    exact ready tableT paired found
  · intro schedule last i v run lookup
    obtain ⟨js, _, s', _, steps, paired⟩ := match_steps tableT tableS held run
    exact ⟨js, s', v, steps, returns paired lookup, rfl⟩
  · rintro ⟨run, fair⟩
    obtain ⟨matched, fairS, _⟩ := match_rounds tableT tableS held (fun _ => 0) run fair
    exact ⟨matched, fairS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
