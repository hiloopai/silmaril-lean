module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Plans
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (Footprint)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open OpenCall (seq)

theorem bind_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {e : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (seq (.val [v]) e))) :
    Step program p i [] (p.replace i (asThread e) p.state) :=
  selected_primitive found (bind_primitive program p.state v e)

theorem discard_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {e : Source.Expr}
    (found : p.threads[i]? = some (.inl (Plan.discard e))) :
    Step program p i [] (p.replace i (asThread e) p.state) :=
  bind_selected found

private theorem view_discard (site : Site) (plans : Plans) (p : Pool) {j : Nat} {plan : Plan}
    (found : plans[j]? = some (some plan)) (ordinary : LoopOrdinary (some site) plans)
    (bound : j + 1 < p.threads.length) (next : Thread) :
    view site plans (p.replace (j + 1) next p.state) = view site plans p := by
  change viewFor (some site) plans (p.replace (j + 1) next p.state) = view site plans p
  rw [view_replace_pending _ plans p found ordinary bound]
  have parkedBound : j + 1 < (park site p).threads.length :=
    by simpa [park, Concurrent.Pool.replace] using bound
  have lookup : (view site plans p).threads[j + 1]? = some (.inr (.val [])) := by
    rw [view, Family.mask_lookup, pending_view, found, List.getElem?_eq_getElem parkedBound]
    rfl
  obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp lookup
  change (⟨(view site plans p).threads.set (j + 1) (.inr (.val [])), p.state⟩ : Pool) = view site plans p
  rw [← eq, List.set_getElem_self within]
  rfl

theorem match_discard {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (target : t.threads[j + 1]? = some (.inl (Plan.discard plan.target)))
    (source : s.threads[j + 1]? = some (.inl (Plan.discard plan.source)))
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧ Related m site fs plans t' s' ∧
        (t'.threads[j + 1]? = some (.inl plan.target) ∧ s'.threads[j + 1]? = some (.inl plan.source)) ∧
        (t'.state = t.state ∧ s'.state = s.state) := by
  have notLoop : j + 1 ≠ site.peer + 1 := by
    intro eq
    rw [Nat.succ.inj eq, rel.loopOrdinary] at atPlan
    cases atPlan
  have boundT := (List.getElem?_eq_some_iff.mp target).1
  have boundS := (List.getElem?_eq_some_iff.mp source).1
  obtain ⟨rfl, rfl⟩ := selected_inv target (bind_primitive _ _ .poison _) actual
  have keepT := view_discard site plans t atPlan rel.loopOrdinary boundT (asThread plan.target)
  have keepS := view_discard site plans s atPlan rel.loopOrdinary boundS (asThread plan.source)
  let nextT := t.replace (j + 1) (asThread plan.target) t.state
  let nextS := s.replace (j + 1) (asThread plan.source) s.state
  have code := start_code (rel.atPending atPlan).certified
  have running := prefix_running code
  have readyT : nextT.threads[j + 1]? = some (.inl plan.target) :=
    (List.getElem?_set_self boundT).trans (congrArg some running.1)
  have readyS : nextS.threads[j + 1]? = some (.inl plan.source) :=
    (List.getElem?_set_self boundS).trans (congrArg some running.2)
  refine ⟨rfl, List.length_set, nextS, discard_selected source,
    ⟨rel.length, ?_, rel.loopPlace, rel.loopOrdinary, ?_, ?_⟩, ⟨readyT, readyS⟩, ⟨rfl, rfl⟩⟩
  · change Example18.Entry.Interleaved.FinitePools.Aliases.Related m fs (view site plans nextT) (view site plans nextS)
    rw [keepT, keepS]
    exact rel.framed
  · change Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Cycling site nextT.threads[site.peer + 1]?
      nextS.threads[site.peer + 1]?
    simp only [nextT, nextS, Concurrent.Pool.replace, List.getElem?_set_ne notLoop]
    exact rel.loop
  · intro k other found
    have cert := rel.atPending found
    refine ⟨⟨cert.certified, cert.footprint, ?_⟩, cert.publicByte⟩
    by_cases same : k = j
    · subst k
      cases Option.some.inj (Option.some.inj (found.symm.trans atPlan))
      exact ⟨_, _, readyT, readyS, code⟩
    · have apart : j + 1 ≠ k + 1 := fun eq => same (Nat.succ.inj eq.symm)
      simp only [nextS, Concurrent.Pool.replace, List.getElem?_set_ne apart]
      exact cert.code

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
