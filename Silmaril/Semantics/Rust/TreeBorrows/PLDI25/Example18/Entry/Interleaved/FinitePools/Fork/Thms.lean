module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Step
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Frame

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork

open PhaseScheduler (Model)
open OpenCall (seq)

/-- The empty spawn label recovers exactly the existing Scheduled pool step. -/
theorem empty_step_iff {program : OpenCall.Program} {p p' : Pool} {i : Nat} :
    Step program p i [] p' ↔ Concurrent.PoolStep (Scheduled.Step program) p i p' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.empty_step_iff

/-- The physical runtime emits at most one child per primitive step. -/
theorem spawn_singleton {program : OpenCall.Program} {p p' : Pool} {i : Nat}
    {spawned : List Source.Expr} (step : Step program p i spawned p') (nonempty : spawned ≠ []) :
    ∃ child, spawned = [child] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.spawn_singleton step nonempty

theorem fork_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {child parent : Source.Expr}
    (found : p.threads[i]? = some (.inl (seq (.fork child) parent))) :
    Step program p i [child] (replaceAndAppend p i (.inl (seq (.val [.poison]) parent)) p.state [child]) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.fork_selected found

/-- Every actual selected step at this peer syntax has the frozen spawn list
and exact physical successor. -/
theorem fork_selected_inv {program : OpenCall.Program} {p p' : Pool} {i : Nat}
    {child parent : Source.Expr} {spawned : List Source.Expr}
    (found : p.threads[i]? = some (.inl (seq (.fork child) parent)))
    (step : Step program p i spawned p') :
    spawned = [child] ∧
      p' = replaceAndAppend p i (.inl (seq (.val [.poison]) parent)) p.state [child] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.fork_selected_inv found step

theorem split_policy {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    (policy : Policy m fs) (split : Split fs j parent child) :
    Policy m (splitFootprints fs j parent child) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.split_policy policy split

/-- The split inherits every per-place restriction from its unsplit footprint. -/
theorem split_sites {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {admit : Sparse.Place → Prop}
    (before : ∀ {k : Nat} {f : Footprint}, fs[k]? = some f → ∀ {p}, p ∈ f → admit p)
    (split : Split fs j parent child) :
    ∀ {k : Nat} {f : Footprint}, (splitFootprints fs j parent child)[k]? = some f → ∀ {p}, p ∈ f → admit p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.split_sites before split

/-- Append the certified peer pair while preserving the other peer frames. -/
theorem frames_append {m : Model} {fs : List Footprint} {t s : Pool} {j : Nat} {parent child : Footprint}
    {pt ps : Thread} {ct cs : Source.Expr}
    (before : Frames m.scalarRel fs t s) (split : Split fs j parent child)
    (parentPair : PeerRelated m.scalarRel parent pt ps)
    (childPair : PeerRelated m.scalarRel child (asThread ct) (asThread cs)) :
    Frames m.scalarRel (splitFootprints fs j parent child)
      (replaceAndAppend t (j + 1) pt t.state [ct])
      (replaceAndAppend s (j + 1) ps s.state [cs]) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.frames_append before split parentPair childPair

/-- The projected append takes its two write permits from the selected
union footprint and retains the aliased caller at its current phase. -/
theorem frame_append {m : Model} {fs : List Footprint} {t s : Pool} {j : Nat} {parent child : Footprint}
    {pt ps : Thread} {ct cs : Source.Expr}
    (related : Aliases.Related m fs t s) (split : Split fs j parent child)
    (parentPair : PeerRelated m.scalarRel parent pt ps)
    (childPair : PeerRelated m.scalarRel child (asThread ct) (asThread cs)) :
    Aliases.Related m (splitFootprints fs j parent child)
      (replaceAndAppend t (j + 1) pt t.state [ct])
      (replaceAndAppend s (j + 1) ps s.state [cs]) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.frame_append related split parentPair childPair

/-- Match a selected peer fork by one source step and establish the ordinary
alias-aware relation on the resulting physical pools. -/
theorem match_peer_fork {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {parentT parentS childT childS : Source.Expr} {t s t' : Pool} {spawned : List Source.Expr}
    (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child parentT parentS childT childS t s)
    (step : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [childT] ∧ Policy m (splitFootprints fs j parent child) ∧
      ∃ s', Matched m.sourceProgram (j + 1) childT childS t s t' s' ∧
        Aliases.Related m (splitFootprints fs j parent child) t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.match_peer_fork
    policy split pending step

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork
