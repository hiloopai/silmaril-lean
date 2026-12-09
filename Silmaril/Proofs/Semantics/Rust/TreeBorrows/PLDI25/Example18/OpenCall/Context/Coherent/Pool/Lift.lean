module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program ResultRel)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Concurrent (RankedPoolSimulation PoolStep PoolSteps Reducible PoolSafe FairDiverges)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

private def update (ranks : Nat → Nat) (i rank : Nat) (j : Nat) : Nat := if j = i then rank else ranks j

private theorem lookupBound {α : Type} {xs : List α} {i : Nat} {x : α}
    (lookup : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp lookup).choose

private theorem peer_exists {r : Nat → Nat} {t s : Pool} {i : Nat} {a : Thread}
    (held : Related slots r t s) (atT : t.threads[i]? = some a) :
    ∃ b, s.threads[i]? = some b := by
  have bound := held.1 ▸ lookupBound atT
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩

private theorem replaced_at {p : Pool} {i : Nat} {a b : Thread} {s : Sparse.State}
    (found : p.threads[i]? = some a) : (p.replace i b s).threads[i]? = some b :=
  List.getElem?_set_self (lookupBound found)

private theorem replace_self {p : Pool} {i : Nat} {a : Thread}
    (found : p.threads[i]? = some a) : p.replace i a p.state = p := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp found
  rcases p with ⟨threads, state⟩
  simp only [Concurrent.Pool.replace, Concurrent.Pool.mk.injEq, and_true]
  exact eq ▸ List.set_getElem_self bound

private theorem running {e a : Source.Expr} (eq : (.inl e : Thread) = asThread a) :
    a = e ∧ a.toResult = none := by
  cases status : a.toResult <;> simp_all [asThread]

private theorem returned {a : Source.Expr} {v : Source.Result} (eq : (.inr v : Thread) = asThread a) :
    a.toResult = some v := by
  cases status : a.toResult <;> simp_all [asThread]

/-- Update the physical pair at one slot, transporting every unselected
slot's relation at exactly its previous rank. -/
private theorem replace_related (compat : Compatible slots)
    {r : Nat → Nat} {t s : Pool} {i rank : Nat} {x y x' y' : Thread} {t' s' : Sparse.State}
    (held : Related slots r t s) (atT : t.threads[i]? = some x) (atS : s.threads[i]? = some y)
    (effect : (slots i).effect t.state s.state t' s')
    (selected : SlotRelated (slots i) rank x' y' t' s') :
    Related slots (update r i rank) (t.replace i x' t') (s.replace i y' s') := by
  refine ⟨by simpa [Concurrent.Pool.replace] using held.1, ?_⟩
  intro j a b lookupT lookupS
  by_cases same : j = i
  · subst j
    rw [replaced_at atT] at lookupT
    rw [replaced_at atS] at lookupS
    cases lookupT
    cases lookupS
    simpa [update, Concurrent.Pool.replace] using selected
  · have atA : t.threads[j]? = some a := by simpa [Concurrent.Pool.replace, Ne.symm same] using lookupT
    have atB : s.threads[j]? = some b := by simpa [Concurrent.Pool.replace, Ne.symm same] using lookupS
    simp only [update, ite_eq_right same, Concurrent.Pool.replace]
    rcases held.2 j a b atA atB with ⟨e, f, rfl, rfl, localRel⟩ | ⟨v, w, rfl, rfl, zero, state, seen⟩
    · exact .inl ⟨e, f, rfl, rfl, compat.related (Ne.symm same) effect localRel⟩
    · exact .inr ⟨v, w, rfl, rfl, zero, compat.world (Ne.symm same) effect state, seen⟩

private theorem ready {r : Nat → Nat} {t s : Pool} {i : Nat} {e : Source.Expr}
    (held : Related slots r t s) (atT : t.threads[i]? = some (.inl e)) :
    Reducible (Entry.Scheduled.Step target) t.state e := by
  obtain ⟨b, atS⟩ := peer_exists held atT
  rcases held.2 i _ b atT atS with ⟨a, back, atA, _, localRel⟩ | ⟨_, _, impossible, _⟩
  · obtain ⟨rfl, status⟩ := running atA
    obtain ⟨next, step⟩ := (slots i).sim.ready localRel status
    exact ⟨asThread next.1, next.2, next.1, step, rfl⟩
  · cases impossible

theorem selected (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Pool} {i : Nat} (held : Related slots r t s)
    (actual : PoolStep (Entry.Scheduled.Step target) t i t') :
    ∃ n r' s', PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      ∀ j, j ∉ List.replicate n i → r' j ≤ r j ∧ (j = i → r' j < r j) := by
  cases actual with
  | @run e next state atT edge =>
    obtain ⟨b, atS⟩ := peer_exists held atT
    rcases held.2 i _ b atT atS with ⟨a, back, atA, rfl, localRel⟩ | ⟨_, _, impossible, _⟩
    · obtain ⟨rfl, _⟩ := running atA
      obtain ⟨out, step, rfl⟩ := edge
      obtain ⟨n, rank, after, trace, smaller, later, effect⟩ :=
        (slots i).advance (next := (out, state)) localRel step
      have matched := (local_replay trace).toPool atS
      have keep := replace_related compat held atT atS effect (.inl ⟨out, after.1, rfl, rfl, later⟩)
      refine ⟨n, update r i rank, _, matched, keep, ?_⟩
      intro j omitted
      by_cases same : j = i
      · subst j
        have zero : n = 0 := by simpa using omitted
        have strict := smaller zero
        simpa [update] using And.intro (Nat.le_of_lt strict) strict
      · simp [update, same]
    · cases impossible

def simulation (compat : Compatible slots) :
    RankedPoolSimulation (Entry.Scheduled.Step target) (Entry.Scheduled.Step source) where
  related := Related slots
  aligned held := held.1
  ready := ready
  advance := selected compat

theorem finish (compat : Compatible slots) : (simulation compat).Finish observe := by
  intro ranks t s i v held atT
  obtain ⟨b, atS⟩ := peer_exists held atT
  rcases held.2 i _ b atT atS with ⟨a, back, atA, rfl, localRel⟩ | ⟨v', w, eq, rfl, _, _, seen⟩
  · obtain ⟨n, w, state, trace, world, seen, effect⟩ := (slots i).finish localRel (returned atA)
    have result : asThread w.toExpr = .inr w := by cases w <;> rfl
    have localRun := local_replay trace
    rw [result] at localRun
    have matched := localRun.toPool atS
    have updated := replace_related compat held atT atS effect (.inr ⟨v, w, rfl, rfl, rfl, world, seen⟩)
    rw [replace_self atT] at updated
    exact ⟨n, _, _, w, matched, updated, replaced_at atS, seen⟩
  · cases eq
    exact ⟨0, ranks, s, w, .refl, held, atS, seen⟩

theorem adequacy (compat : Compatible slots) {r : Nat → Nat} {t s : Pool}
    (held : Related slots r t s) :
    (FairDiverges (Entry.Scheduled.Step target) t → FairDiverges (Entry.Scheduled.Step source) s) ∧
    (∀ {schedule : List Nat} {last : Pool} {i : Nat} {v : Source.Result},
      PoolSteps (Entry.Scheduled.Step target) t schedule last → last.threads[i]? = some (.inr v) →
      ∃ schedule' last' w, PoolSteps (Entry.Scheduled.Step source) s schedule' last' ∧
        last'.threads[i]? = some (.inr w) ∧ observe v w) ∧ PoolSafe (Entry.Scheduled.Step target) t := by
  let sim := simulation compat
  exact ⟨sim.matchFairDivergence (finish compat) held,
    (fun trace atResult => sim.matchReturn (finish compat) held trace atResult), sim.targetSafe held⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
