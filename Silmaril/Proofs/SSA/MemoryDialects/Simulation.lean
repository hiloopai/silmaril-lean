module

public import Silmaril.SSA.MemoryDialects.Simulation.Defs
import Silmaril.SSA.MemoryDialects.Race.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Buffer

/-! Immediate propagation embeds SC. For the converse, match SC to the
logical value of each address and track the future of every pending write. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects
open Silmaril.SSA.MemoryDialects

variable {V : Type}

private theorem read_old [DecidableEq V] {v x : V} {old : Option V}
    (h : (Access.read x).effect old = some v) : old = some v := by
  cases old <;> simp [Access.effect] at h
  exact congrArg some h.2

private theorem put_self {s : World V} {a : Nat} {v : V} (h : s.heap a = some v) :
    s.put a v = s := by simp [World.put, ← h]

private theorem flush_single (s : World V) (t a : Nat) (v : V) :
    Flush (s.embed.enqueue t a v) (s.put a v).embed := by
  have head : (s.embed.enqueue t a v).queue t = [(a, v)] := by
    simp [Buffered.enqueue, World.embed]
  simpa [Buffered.enqueue, World.embed, Function.update_idem] using Flush.head head

theorem embed_path [DecidableEq V] {s s' : World V} {es : List (Event V)}
    (path : (sc V).Path s es s') : (tso V).Path s.embed es s'.embed := by
  induction path with
  | nil => exact .nil _
  | silent bad => exact False.elim bad
  | @visible s _ _ _ _ step _ ih =>
    change SCStep _ _ _ at step
    cases step with
    | sync ok => exact .visible (TSOStep.sync rfl ok) ih
    | @cell t a k v live typed effect =>
      have issue : TSOStep s.embed (.cell t a k) (s.embed.after t a k v) :=
        .cell live typed (fun _ => rfl) effect
      apply Semantics.Operational.Labelled.Path.visible issue
      cases k with
      | read => rwa [put_self (read_old effect)] at ih
      | write => exact .silent (flush_single s t a v) ih
      | alloc => exact ih
      | cas => exact ih

variable {s : World V} {b : Buffered V}

theorem realizes_embed (s : World V) : Realizes s.embed s :=
  ⟨rfl, fun _ => ⟨0, by simp [Buffered.sole, World.embed], rfl⟩⟩

theorem realizes_view (rel : Realizes b s) {t a : Nat} (sole : b.sole t a) :
    s.heap a = b.view t a := by
  obtain ⟨u, other, eq⟩ := rel.cell a
  by_cases same : u = t
  · exact same ▸ eq
  rw [eq, Buffered.view, Buffered.view, overlay_miss _ (fun v h => same (sole u v h)),
    overlay_miss _ (fun v h => same (other t v h).symm)]

theorem realizes_drained (rel : Realizes b s) (empty : b.drained) : b.shared = s := by
  have heaps : b.shared.heap = s.heap := by
    funext a
    obtain ⟨t, _, eq⟩ := rel.cell a
    simpa [Buffered.view, empty t, overlay] using eq.symm
  exact congrArg₂ World.mk heaps rel.control

private theorem flush_subset {b' : Buffered V} (flush : Flush b b') {t a : Nat} {v : V}
    (mem : (a, v) ∈ b'.queue t) : (a, v) ∈ b.queue t := by
  cases flush with
  | @head u _ _ rest head =>
    by_cases eq : t = u
    · subst t
      rw [head]
      simp only [Function.update_self] at mem
      exact .tail _ mem
    · simpa [eq] using mem

theorem realizes_flush {b' : Buffered V} (rel : Realizes b s) (flush : Flush b b') :
    Realizes b' s := by
  have sub {t a} (sole : b.sole t a) : b'.sole t a :=
    fun u v h => sole u v (flush_subset flush h)
  cases flush with
  | @head t a v rest head =>
    refine ⟨rel.control, fun x => ?_⟩
    obtain ⟨u, sole, eq⟩ := rel.cell x
    refine ⟨u, sub sole, eq.trans ?_⟩
    by_cases own : u = t
    · subst u
      rw [view_flush head]
    · have ne : x ≠ a := by
        rintro rfl
        exact own (sole t v (by simp [head])).symm
      simp only [Buffered.view, Function.update_of_ne own]
      exact overlay_congr _ (by simp [World.put, ne])

private theorem realizes_direct (rel : Realizes b s) {t a : Nat} (sole : b.sole t a)
    (empty : b.queue t = []) (v : V) :
    Realizes ⟨b.shared.put a v, b.queue⟩ (s.put a v) := by
  refine ⟨rel.control, fun x => ?_⟩
  by_cases eq : x = a
  · subst x
    exact ⟨t, sole, by simp [World.put, Buffered.view, overlay, empty]⟩
  · obtain ⟨u, hu, he⟩ := rel.cell x
    refine ⟨u, hu, ?_⟩
    simp only [World.put, Function.update_of_ne eq, he, Buffered.view]
    exact overlay_congr _ (by simp [eq])

private theorem enqueue_mem {t a u x : Nat} {v y : V}
    (mem : (x, y) ∈ (b.enqueue t a v).queue u) :
    (x, y) ∈ b.queue u ∨ u = t ∧ x = a := by
  by_cases eq : u = t
  · subst u
    simp only [Buffered.enqueue, Function.update_self, List.mem_append,
      List.mem_singleton, Prod.mk.injEq] at mem
    exact mem.imp_right (fun pair => ⟨rfl, pair.1⟩)
  · exact .inl (by simpa [Buffered.enqueue, eq] using mem)

private theorem realizes_enqueue (rel : Realizes b s) {t a : Nat} (sole : b.sole t a) (v : V) :
    Realizes (b.enqueue t a v) (s.put a v) := by
  refine ⟨rel.control, fun x => ?_⟩
  by_cases eq : x = a
  · subst x
    refine ⟨t, ?_, by simp [World.put, view_enqueue]⟩
    intro u y mem
    exact (enqueue_mem mem).elim (sole u y) And.left
  · obtain ⟨u, hu, he⟩ := rel.cell x
    refine ⟨u, ?_, ?_⟩
    · intro z y mem
      exact (enqueue_mem mem).elim (hu z y) (fun pair => (eq pair.2).elim)
    · by_cases own : u = t
      · subst u
        simp [World.put, view_enqueue, eq, he]
      · simp [World.put, view_other own, eq, he]

/-- An unpropagated store still has no causal successor outside its issuing thread.
The race check for this store must therefore hold from the singleton past. -/
private def Pending (b : Buffered V) (es : List (Event V)) : Prop :=
  ∀ t a v, (a, v) ∈ b.queue t → ordered .conflicts a true [.thread t] es

private theorem spread_unrelated {u t : Nat} (ne : u ≠ t) (op : Sync) :
    spread [.thread u] t op = [.thread u] := by
  cases op <;> simp [spread, Sync.link, Ne.symm ne]

private theorem pending_cell [DecidableEq V] {t a : Nat} {k : Access V} {es : List (Event V)}
    (pending : Pending b (.cell t a k :: es)) (valid : b.valid)
    (typed : k.accepts (b.shared.control.atomic a)) (empty : k.drains → b.queue t = [])
    {w : V} (effect : k.effect (b.view t a) = some w) : b.sole t a ∧ Pending b es := by
  constructor
  · intro u v mem
    have h := pending u a v mem
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq, RacePolicy.clash,
      Bool.true_or, List.mem_singleton, Holder.thread.injEq] at h
    cases k with
    | read | write => exact (h.1 trivial rfl trivial).symm
    | cas => simp [Access.accepts, (valid u a v mem).2.2] at typed
    | alloc =>
      have mapped := (valid u a v mem).1
      simp [Buffered.view, empty rfl, overlay] at effect
      cases old : b.shared.heap a <;> simp_all [Access.effect]
  · intro u x v mem
    have h := pending u x v mem
    simp only [ordered, Bool.and_eq_true] at h
    exact h.2

private theorem reverse_path [DecidableEq V] {b' : Buffered V} {es : List (Event V)}
    (path : (tso V).Path b es b') (free : raceFree .conflicts es) (pending : Pending b es)
    (rel : Realizes b s) (valid : b.valid) : ∃ s', (sc V).Path s es s' ∧ Realizes b' s' := by
  induction path generalizing s with
  | nil => exact ⟨s, .nil _, rel⟩
  | silent flush _ ih =>
    exact ih free (fun t a v mem => pending t a v (flush_subset flush mem))
      (realizes_flush rel flush) (flush_valid valid flush)
  | @visible b _ _ es _ issue _ ih =>
    change TSOStep _ _ _ at issue
    have validNext := step_valid valid issue
    cases issue with
    | @sync t op c empty ok =>
      have next : Pending { b with shared := { b.shared with control := c } } es := by
        intro u x v mem
        have ne : u ≠ t := by rintro rfl; simp [empty] at mem
        simpa [ordered, spread_unrelated ne] using pending u x v mem
      obtain ⟨s', tail, endRel⟩ := ih (s := { s with control := c }) free next ⟨rfl, rel.cell⟩ validNext
      exact ⟨s', .visible (SCStep.sync (rel.control ▸ ok)) tail, endRel⟩
    | @cell t a k v live typed empty effect =>
      obtain ⟨sole, waiting⟩ := pending_cell pending valid typed empty effect
      rw [← realizes_view rel sole] at effect
      simp only [raceFree, Bool.and_eq_true, decide_eq_true_eq] at free
      have nextRel : Realizes (b.after t a k v) (s.put a v) := by
        cases k with
        | read => rwa [put_self (read_old effect)]
        | write => exact realizes_enqueue rel sole v
        | alloc => exact realizes_direct rel sole (empty rfl) v
        | cas => exact realizes_direct rel sole (empty rfl) v
      have next : Pending (b.after t a k v) es := by
        cases k with
        | read | alloc | cas => exact waiting
        | write =>
          intro u x y mem
          rcases enqueue_mem mem with before | ⟨rfl, rfl⟩
          · exact waiting u x y before
          · exact free.1 rfl
      obtain ⟨s', tail, endRel⟩ := ih free.2 next nextRel validNext
      exact ⟨s', .visible (SCStep.cell (rel.control ▸ live) (rel.control ▸ typed) effect) tail, endRel⟩

variable [DecidableEq V] {es : List (Event V)}

theorem raceFree_simulation (path : (tso V).Path s.embed es b) (free : ¬ Race .conflicts es) :
    ∃ s', (sc V).Path s es s' ∧ Realizes b s' :=
  reverse_path path ((raceFree_iff ..).mpr free)
    (by simp [Pending, World.embed]) (realizes_embed s) (by simp [Buffered.valid, World.embed])

theorem raceFree_drained (path : (tso V).Path s.embed es b)
    (free : ¬ Race .conflicts es) (empty : b.drained) : (sc V).Path s es b.shared := by
  obtain ⟨s', run, rel⟩ := raceFree_simulation path free
  rwa [realizes_drained rel empty]

theorem raceFree_finishes {o : Semantics.Operational.Outcome (Heap V)}
    (free : ¬ Race .conflicts es) :
    (tso V).Finishes s.embed es o ↔ (sc V).Finishes s es o := by
  constructor
  · rintro ⟨b, path, empty, done, result⟩
    exact ⟨b.shared, raceFree_drained path free empty, done, result⟩
  · rintro ⟨s', path, done, result⟩
    exact ⟨s'.embed, embed_path path, fun _ => rfl, done, result⟩

theorem allows_sc_tso {p : RacePolicy} {prefixes : List (Event V) → Prop}
    {o : Semantics.Operational.Outcome (Heap V)} (h : allows (sc V) p prefixes s es o) :
    allows (tso V) p prefixes s.embed es o := by
  rcases h with ⟨bad, legal, ub⟩ | ⟨legal, last, path, done, result⟩
  · obtain ⟨⟨last, path⟩, race⟩ := checked_ub_iff.mp ub
    exact .inl ⟨bad, legal, checked_ub_iff.mpr ⟨⟨last.embed, embed_path path⟩, race⟩⟩
  · exact .inr ⟨legal, last.embed, embed_path path, fun _ => rfl, done, result⟩

theorem owned_allows {prefixes : List (Event V) → Prop} {p : RacePolicy}
    {o : Semantics.Operational.Outcome (Heap V)}
    (cert : ∀ log, prefixes log → ∃ before after, Owns before log after) :
    allows (tso V) p prefixes s.embed es o ↔ prefixes es ∧ (sc V).Finishes s es o := by
  constructor
  · rintro (⟨bad, legal, ub⟩ | ⟨legal, finish⟩)
    · obtain ⟨_, _, proof⟩ := cert bad legal
      exact ((raceFree_iff ..).mp (proof.raceFree p) (checked_ub_iff.mp ub).2).elim
    · obtain ⟨_, _, proof⟩ := cert es legal
      exact ⟨legal, (raceFree_finishes ((raceFree_iff ..).mp (proof.raceFree _))).mp finish⟩
  · exact fun h => allows_sc_tso (.inr h)

end Silmaril.Proofs.SSA.MemoryDialects
