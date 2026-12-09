module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Fair
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule physicalRank)

theorem append_alignment {xs ys us vs : List Nat}
    (head : MatchesSchedule xs ys) (tail : MatchesSchedule us vs) :
    MatchesSchedule (xs ++ us) (ys ++ vs) := by
  induction head with
  | nil => exact tail
  | cons n _ ih => simpa only [List.cons_append, List.append_assoc] using MatchesSchedule.cons n ih

theorem slot_bound {p : Pool} {i : Nat} {x : Thread} (lookup : p.threads[i]? = some x) :
    i < p.threads.length := (List.getElem?_eq_some_iff.mp lookup).1

theorem step_length {program : OpenCall.Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (edge : Step program p i spawned q) : q.threads.length = p.threads.length + spawned.length := by
  cases edge
  simp [replaceAndAppend, Concurrent.Pool.replace]

theorem step_other {program : OpenCall.Program} {p q : Pool} {i j : Nat} {spawned : List Source.Expr}
    (edge : Step program p i spawned q) (old : j < p.threads.length) (other : j ≠ i) :
    q.threads[j]? = p.threads[j]? := by
  cases edge
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left (by simpa using old),
    List.getElem?_set_ne other.symm]

theorem step_active {program : OpenCall.Program} {p q : Pool} {i : Nat} {spawned : List Source.Expr}
    (edge : Step program p i spawned q) : activeAt p i := by
  cases edge with
  | run found _ => exact ⟨_, found⟩

theorem steps_other {program : OpenCall.Program} {p q : Pool} {is : List Nat} {j : Nat}
    (run : Finite.Steps program p is q) (old : j < p.threads.length) (omitted : j ∉ is) :
    q.threads[j]? = p.threads[j]? := by
  induction run with
  | refl => rfl
  | @cons p next _ _ _ _ edge _ ih =>
    simp only [List.mem_cons, not_or] at omitted
    have grown : j < next.threads.length := by rw [step_length edge]; omega
    exact (ih grown omitted.2).trans (step_other edge old omitted.1)

theorem related_length {m : Model} {fs : List Footprint} {t s : Pool} (related : Finite.Related m fs t s) :
    t.threads.length = s.threads.length := by
  cases related with
  | settled related =>
    obtain ⟨_, _, _, _, frames, _⟩ := related
    exact frames.targetLength.trans frames.sourceLength.symm
  | pending _ pending => exact pending.targetLength.trans pending.sourceLength.symm

theorem source_active {m : Model} {fs : List Footprint} {t s : Pool}
    (programs : RelatedPrograms m) (related : Finite.Related m fs t s) {i : Nat} (active : activeAt s i) :
    activeAt t i := by
  obtain ⟨e, atS⟩ := active
  have bound : i < t.threads.length := (related_length related).symm ▸ slot_bound atS
  have atT : t.threads[i]? = some t.threads[i] := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
  generalize t.threads[i] = thread at atT
  cases thread with
  | inl e => exact ⟨e, atT⟩
  | inr v =>
    obtain ⟨w, found, _⟩ := Finite.returns programs related atT
    rw [atS] at found
    cases found

/-- The rank bound ranges over slots present at the start. An index born
later can acquire its initial rank, and any matched birth takes a source step. -/
theorem match_indexed_steps {tp sp : OpenCall.Program} {t s t' : Pool} {is : List Nat}
    (sim : IndexedSteps tp sp) {r : Nat → Nat} (related : sim.related r t s)
    (guard : sim.sourceGuard s) (run : Finite.Steps tp t is t') :
    ∃ js r' s', MatchesSchedule is js ∧ Finite.Steps sp s js s' ∧ sim.related r' t' s' ∧
      (js = [] → t'.threads.length = t.threads.length) ∧
      ∀ j, j < t.threads.length → j ∉ js → r' j ≤ r j ∧
        (j ∈ is → r' j < r j) := by
  induction run generalizing s r with
  | refl =>
    exact ⟨[], r, s, .nil, .refl, related, fun _ => rfl, fun _ _ _ => ⟨Nat.le_refl _, by simp⟩⟩
  | @cons t mid t' i spawned is edge tail ih =>
    obtain ⟨n, rank, midS, first, nextRelated, stutter, firstRanks⟩ := sim.step related guard edge
    obtain ⟨js, r', s', aligned, rest, lastRelated, noGrowth, ranks⟩ :=
      ih nextRelated (sim.after guard first)
    refine ⟨_, r', s', .cons n aligned, Finite.append first rest, lastRelated, ?_, ?_⟩
    · intro empty
      obtain ⟨firstEmpty, tailEmpty⟩ := List.append_eq_nil_iff.mp empty
      have zero : n = 0 := by simpa using firstEmpty
      rw [noGrowth tailEmpty, step_length edge, stutter zero]
      rfl
    · intro j old omitted
      have midBound : j < mid.threads.length := by rw [step_length edge]; omega
      have tailRank := ranks j midBound (fun h => omitted (List.mem_append_right _ h))
      have firstRank := firstRanks j old (fun h => omitted (List.mem_append_left _ h))
      refine ⟨Nat.le_trans tailRank.1 firstRank.1, ?_⟩
      intro mem
      rcases List.mem_cons.mp mem with first | later
      · exact Nat.lt_of_le_of_lt tailRank.1 (firstRank.2 first)
      · exact Nat.lt_of_lt_of_le (tailRank.2 later) firstRank.1

@[expose] def indexed_of_physical {tp sp : OpenCall.Program} (sim : RankedSimulation tp sp) :
    IndexedSimulation tp sp where
  related r t s := r = physicalRank t ∧ sim.related t s
  active := fun held => sim.active held.2
  sourceGuard := Finite.Safe sp
  after := by
    intro _ _ _ safe run
    exact Finite.reachable_safe safe run
  step := by
    rintro _ t s t' i spawned ⟨rfl, held⟩ safe edge
    obtain ⟨n, s', run, related, smaller⟩ := sim.step held safe edge
    refine ⟨n, physicalRank t', s', run, ⟨rfl, related⟩, fun h => (smaller h).1, ?_⟩
    intro j old omitted
    by_cases selected : j = i
    · subst j
      have zero : n = 0 := by simpa using omitted
      exact ⟨Nat.le_of_lt (smaller zero).2, fun _ => (smaller zero).2⟩
    · have same : physicalRank t' j = physicalRank t j := by
        simp only [physicalRank, step_other edge old selected]
      exact ⟨Nat.le_of_eq same, fun h => (selected h).elim⟩

theorem match_ranked_steps_for {tp sp : OpenCall.Program} {t s t' : Pool} {is : List Nat}
    (sim : RankedSimulation tp sp) (related : sim.related t s)
    (safe : Finite.Safe sp s) (run : Finite.Steps tp t is t') :
    ∃ js s', MatchesSchedule is js ∧ Finite.Steps sp s js s' ∧ sim.related t' s' ∧
      (js = [] → t'.threads.length = t.threads.length) ∧
      ∀ j, j < t.threads.length → j ∉ js → physicalRank t' j ≤ physicalRank t j ∧
        (j ∈ is → physicalRank t' j < physicalRank t j) := by
  obtain ⟨js, _, s', aligned, steps, ⟨rfl, held⟩, growth, ranks⟩ :=
    match_indexed_steps (indexed_of_physical sim).toIndexedSteps (r := physicalRank t) ⟨rfl, related⟩ safe run
  exact ⟨js, s', aligned, steps, held, growth, ranks⟩

@[expose] def finite_ranked {m : Model} (programs : RelatedPrograms m) :
    RankedSimulation m.targetProgram m.sourceProgram where
  related t s := ∃ fs, Policy m fs ∧ Finite.Related m fs t s
  active := by
    rintro _ _ _ ⟨_, _, related⟩ active
    exact source_active programs related active
  step := by
    rintro _ _ _ _ _ ⟨fs, policy, related⟩ safe edge
    obtain ⟨n, fs', s', run, policy', related', rank, growth⟩ :=
      Finite.match_step programs policy related safe edge
    refine ⟨n, s', run, ⟨fs', policy', related'⟩, fun zero => ⟨?_, rank zero⟩⟩
    rcases growth with ⟨empty, _⟩ | ⟨_, _, _, one, _, _⟩
    · exact empty
    · omega

theorem match_ranked_steps {m : Model} {fs : List Footprint} {t s t' : Pool} {is : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Finite.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (run : Finite.Steps m.targetProgram t is t') :
    ∃ js fs' s', MatchesSchedule is js ∧ Finite.Steps m.sourceProgram s js s' ∧
      Policy m fs' ∧ Finite.Related m fs' t' s' ∧
      (js = [] → t'.threads.length = t.threads.length) ∧
      ∀ j, j < t.threads.length → j ∉ js → physicalRank t' j ≤ physicalRank t j ∧
        (j ∈ is → physicalRank t' j < physicalRank t j) := by
  obtain ⟨js, s', aligned, steps, ⟨fs', policy', related'⟩, growth, ranks⟩ :=
    match_ranked_steps_for (finite_ranked programs) ⟨fs, policy, related⟩ safe run
  exact ⟨js, fs', s', aligned, steps, policy', related', growth, ranks⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair
