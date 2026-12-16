module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Observations

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree)
open Cslib (LTS)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) (b : Row V)

theorem bisimulation : (machineLTS M b).IsBisimulation (treeLTS M (Result M b))
    (fun q t => denote q = t) := by
  rintro q _ rfl e
  constructor
  · rintro _ ⟨k, first, ok, rfl⟩
    exact ⟨_, ⟨denote ∘ k, first_sound first, ok, rfl⟩, rfl⟩
  · rintro _ ⟨f, root, ok, rfl⟩
    obtain ⟨k, first, rfl⟩ := (node_iff _ _ _).1 root
    exact ⟨_, ⟨k, first, ok, rfl⟩, rfl⟩

variable {M b}

theorem path_iff (q : Config M b) (es : Trace M) (t : Behavior M b) :
    (treeLTS M (Result M b)).MTr (denote q) es t ↔
      ∃ r, (machineLTS M b).MTr q es r ∧ denote r = t := by
  have h := bisimulation M b
  refine ⟨h.flip_isSimulation.sim_trace (s₂ := q) rfl es t, ?_⟩
  rintro ⟨r, path, rfl⟩
  obtain ⟨_, ht, rfl⟩ := h.bisim_trace (s₁ := q) rfl es r path
  exact ht

private theorem end_iff (q : Config M b) (o : Ending M b) :
    treeEnd (denote q) o ↔ machineEnd q o := by
  cases o with
  | returned r => exact ret_iff q r
  | silent => exact silent_iff q
  | blocked a =>
    constructor
    · rintro ⟨⟨k, eq⟩, off⟩
      obtain ⟨f, first, _⟩ := (node_iff q a k).1 eq
      exact ⟨⟨f, first⟩, off⟩
    · rintro ⟨⟨k, first⟩, off⟩
      exact ⟨⟨_, first_sound first⟩, off⟩

/-- Lift the given infinite run one label at a time. Unrelated finite
runs of unbounded length would not suffice. -/
private theorem stream_of {X Y E : Type} {L : LTS X E} {K : LTS Y E} {R : X → Y → Prop}
    (h : L.IsSimulation K R) {x : X} {y : Y} (hr : R x y) (es : Nat → E)
    (run : Stream L x es) : Stream K y es := by
  obtain ⟨xs, rfl, path⟩ := run
  let S := fun n => {z // R (xs n) z}
  have step (n) (z : S n) : ∃ w : S (n + 1), K.Tr z.val (es n) w.val := by
    obtain ⟨w, hw, rel⟩ := h.follow z.property (path n)
    exact ⟨⟨w, rel⟩, hw⟩
  let ys : (n : Nat) → S n := Nat.rec ⟨y, hr⟩ (fun n z => (step n z).choose)
  exact ⟨fun n => (ys n).val, rfl, fun n => (step n (ys n)).choose_spec⟩

theorem observes_iff (q : Config M b) (o : Observation M b) :
    treeObserves (denote q) o ↔ observes q o := by
  cases o with
  | forever es =>
    have h := bisimulation M b
    exact ⟨stream_of h.flip_isSimulation rfl es, stream_of h.isSimulation rfl es⟩
  | after es last =>
    constructor
    · rintro ⟨t, path, stop⟩
      obtain ⟨r, steps, rfl⟩ := (path_iff _ _ _).1 path
      exact ⟨r, steps, (end_iff r last).1 stop⟩
    · rintro ⟨r, path, stop⟩
      exact ⟨denote r, (path_iff _ _ _).2 ⟨r, path, rfl⟩, (end_iff r last).2 stop⟩

theorem exists_observation (t : Behavior M b) : ∃ o, treeObserves t o := by
  classical
  let L := treeLTS M (Result M b)
  let finite := fun u : Behavior M b => ∃ es o, treeObserves u (.after es o)
  by_cases hf : finite t
  · obtain ⟨es, o, h⟩ := hf
    exact ⟨.after es o, h⟩
  have live : InfiniteTrace L.UnlabelledTr t := by
    refine InfiniteTrace.coinduct (fun u => ¬ finite u) ?_ hf
    intro u h
    rcases Tree.cases u with e | ⟨y, e⟩ | ⟨a, k, e⟩
    · exact (h ⟨[], .silent, u, .refl, e⟩).elim
    · exact (h ⟨[], .returned y, u, .refl, e⟩).elim
    · by_cases off : allowed M a = ∅
      · exact (h ⟨[], .blocked a, u, .refl, ⟨k, e⟩, off⟩).elim
      obtain ⟨r, ok⟩ := Set.nonempty_iff_ne_empty.mpr off
      have step : L.Tr u ⟨a, r⟩ (k r) := ⟨k, e, ok, rfl⟩
      refine ⟨_, ⟨_, step⟩, ?_⟩
      rintro ⟨es, last, w, steps, stop⟩
      exact h ⟨_, last, w, .stepL step steps, stop⟩
  obtain ⟨xs, init, path⟩ := live
  exact ⟨.forever fun n => (path n).choose, xs, init, fun n => (path n).choose_spec⟩

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
