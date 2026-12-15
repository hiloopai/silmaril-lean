module

public import Silmaril.SSA.MemoryDialects.History.Defs
public import Silmaril.Proofs.SSA.MemoryDialects.Ranking
import Silmaril.Proofs.SSA.MemoryDialects.Buffer

/-! The past accessible to an issuer includes published writes and exactly its
own FIFO. A publication moves one ranked write from the FIFO into the common
past. No corresponding RA step is needed. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.History
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.History

variable {V : Type}

private structure Matches (n : Nat) (q : Queues V) (b : Buffered V)
    (P : Past V) (r : State V) : Prop where
  control : r.base.control = b.shared.control
  shared : Reflects r.base.heap P b.shared.heap
  time : ∀ x ∈ P, x.rank < n
  issued : ∀ x, x ∈ r.issued ↔ x ∈ P ∨ ∃ h, x ∈ q h
  typed : ∀ x ∈ r.issued, (r.base.heap x.addr).isSome ∧ r.base.control.atomic x.addr = false
  known : ∀ h, r.known h ⊆ including P (q h)
  closed : ∀ h x, x ∈ including P (q h) → r.release x ⊆ including P (q h)
  earlier : ∀ x ∈ r.issued, ∀ y ∈ r.release x, y.rank ≤ x.rank

variable {n : Nat} {q : Queues V} {b : Buffered V} {P : Past V}
  {r : State V} {t a : Nat} {v : V}

private theorem Matches.available (m : Matches n q b P r) (h : Holder) :
    including P (q h) ⊆ r.issued := fun x hx =>
  (m.issued x).mpr (hx.imp_right (fun mem => ⟨h, mem⟩))

private theorem Matches.view (m : Matches n q b P r) (rk : Ranking n q b.queue) (t : Nat) :
    Reflects r.base.heap (including P (q (.thread t))) (b.view t) := by
  have ref := reflects_overlay m.shared (q (.thread t)) (rk.sorted _)
    (fun y hy x hx => lt_of_lt_of_le (m.time y hy) (rk.future _ x hx))
  simpa [rk.erased, entries, Buffered.view] using ref

private theorem Matches.flush {rest : Buffer V} (x : Write V) (stamp : x.rank = n)
    (m : Matches n (restore q t x) b P r)
    (next : Ranking (n+1) q (Function.update b.queue t rest)) :
    Matches (n+1) q ⟨b.shared.put x.addr x.value, Function.update b.queue t rest⟩ (insert x P) r := by
  have old (h) : including P (restore q t x h) ⊆ including (insert x P) (q h) := by
    rintro y (pub | mem)
    · exact .inl (.inr pub)
    rcases restore_mem.mp mem with mem | ⟨_, rfl⟩
    · exact .inr mem
    · exact .inl (.inl rfl)
  have hx : x ∈ including P (restore q t x (.thread t)) :=
    .inr (restore_mem.mpr (.inr ⟨rfl, rfl⟩))
  have release : r.release x ⊆ insert x P := by
    intro y hy
    rcases old _ (m.closed _ _ hx hy) with pub | mem
    · exact pub
    have := m.earlier x (m.available _ hx) y hy
    have := next.future _ y mem
    omega
  refine ⟨m.control, reflects_insert m.shared x (fun y hy _ => by rw [stamp]; exact (m.time y hy).le),
    ?_, ?_, m.typed, fun h => (m.known h).trans (old h), ?_, m.earlier⟩
  · rintro y (rfl | hy)
    · omega
    · exact Nat.lt_succ_of_lt (m.time y hy)
  · intro y
    rw [m.issued]
    simp only [restore_mem, Set.mem_insert_iff]
    grind
  · intro h y hy z hz
    rcases hy with (rfl | pub) | mem
    · exact .inl (release hz)
    · exact old h (m.closed h _ (.inl pub) hz)
    · exact old h (m.closed h _ (.inr (restore_mem.mpr (.inl mem))) hz)

private theorem Matches.acquire {src : Option (Write V)} (m : Matches n q b P r)
    (see : Source r.base.heap (including P (q (.thread t))) (including P (q (.thread t)))
      a (some v) src) : Matches n q b P (r.acquire t src) := by
  cases src with
  | none => exact m
  | some x =>
    have hx : x ∈ including P (q (.thread t)) := by
      generalize some v = val at see
      cases see; assumption
    refine ⟨m.control, m.shared, m.time, m.issued, m.typed, ?_, m.closed, m.earlier⟩
    intro h
    by_cases eq : h = .thread t
    · subst h
      simpa [State.acquire] using Set.union_subset (m.known _) (m.closed _ _ hx)
    · simpa [State.acquire, eq] using m.known h

private theorem Matches.sync {op : Sync} {c : Control} (m : Matches n q b P r)
    (rank : Ranking n q b.queue) (empty : b.queue t = []) (ok : b.shared.control.step t op = .ok c) :
    Matches n q { b with shared := { b.shared with control := c } } P (r.sync t op c) := by
  refine ⟨rfl, m.shared, m.time, m.issued, ?_, ?_, m.closed, m.earlier⟩
  · intro x hx
    simpa [State.sync, control_atomic ok, m.control] using m.typed x hx
  intro h
  cases edge : op.link t with
  | none => simpa [State.sync, edge] using m.known h
  | some pair =>
    obtain ⟨src, dst⟩ := pair
    have drained : q src = [] := by
      apply rank.empty
      cases op <;> simp [Sync.link] at edge <;> simp [← edge.1, entries, empty]
    have sub : r.known src ⊆ including P (q dst) := by
      intro x hx
      rcases m.known src hx with pub | mem
      · exact .inl pub
      · simp [drained] at mem
    by_cases eq : h = dst
    · subst h
      simpa [State.sync, edge] using Set.union_subset (m.known dst) sub
    · simpa [State.sync, edge, eq] using m.known h

private theorem Matches.mapped (m : Matches n q b P r) (rk : Ranking n q b.queue)
    (t a : Nat) : (r.base.heap a).isSome = (b.view t a).isSome := by
  obtain ⟨src, see⟩ := m.view rk t a
  generalize b.view t a = val at see ⊢
  cases see with
  | initial => rfl
  | message hx same =>
    subst a
    exact (m.typed _ (m.available _ hx)).1

private theorem Matches.direct [DecidableEq V] (m : Matches n q b P r)
    (rk : Ranking n q b.queue) {k : Access V} (barrier : k.drains)
    (live : (b.shared.control.thread t).live) (typed : k.accepts (b.shared.control.atomic a))
    (effect : k.effect (b.view t a) = some v) :
    Step r (.cell t a k) { r with base := r.base.put a v } ∧
    Matches n q ⟨b.shared.put a v, b.queue⟩ P { r with base := r.base.put a v } := by
  have miss : ∀ x ∈ r.issued, x.addr ≠ a := by
    intro x hx eq
    obtain ⟨mapped, plain⟩ := m.typed x hx
    rw [eq, m.control] at plain
    rw [eq, m.mapped rk t] at mapped
    cases k with
    | read | write => contradiction
    | cas => simp [Access.accepts, plain] at typed
    | alloc => cases he : b.view t a <;> simp [he, Access.effect] at mapped effect
  obtain ⟨_, see⟩ := m.view rk t a
  rw [source_empty see (fun x hx => miss x (m.available _ hx))] at effect
  refine ⟨.direct barrier (.cell (m.control ▸ live) (m.control ▸ typed) effect),
    m.control, reflects_direct m.shared (fun x hx => miss x ((m.issued x).mpr (.inl hx))) v,
    m.time, m.issued, ?_, m.known, m.closed, m.earlier⟩
  intro x hx
  simpa [World.put, miss x hx] using m.typed x hx

private theorem Matches.store [DecidableEq V] (x : Write V) (m : Matches n q b P r)
    (rank : Ranking n (push q t x) (b.enqueue t x.addr x.value).queue)
    (live : (r.base.control.thread t).live)
    (plain : r.base.control.atomic x.addr = false) (mapped : (r.base.heap x.addr).isSome) :
    Step r (.cell t x.addr (.write x.value)) (r.publish t x) ∧
    Matches n (push q t x) (b.enqueue t x.addr x.value) P (r.publish t x) := by
  have new : x ∈ push q t x (.thread t) := push_mem.mpr (.inr ⟨rfl, rfl⟩)
  have later : ∀ y ∈ including P (q (.thread t)), y.rank < x.rank := by
    rintro y (pub | mem)
    · exact lt_of_lt_of_le (m.time y pub) (rank.future _ _ new)
    have order := rank.sorted (.thread t)
    simp only [push, Function.update_self, List.pairwise_append] at order
    exact order.2.2 y mem x (.head _)
  have fresh : ∀ y ∈ r.issued, y.rank ≠ x.rank := by
    intro y hy eq
    rcases (m.issued y).mp hy with pub | ⟨h, mem⟩
    · exact Nat.ne_of_lt (later y (.inl pub)) eq
    have own := rank.exclusive h _ y x (push_mem.mpr (.inl mem)) new eq
    exact Nat.ne_of_lt (later y (.inr (own ▸ mem))) eq
  have before (h) : including P (q h) ⊆ including P (push q t x h) := by
    intro y hy
    exact hy.imp_right (fun mem => push_mem.mpr (.inl mem))
  have seen : insert x (r.known (.thread t)) ⊆ including P (push q t x (.thread t)) :=
    Set.insert_subset (.inr new) ((m.known _).trans (before _))
  refine ⟨.write x live plain mapped fresh (fun y hy _ => later y (m.known _ hy)),
    m.control, m.shared, m.time, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    simp only [State.publish, Set.mem_insert_iff, m.issued, push_mem]
    grind
  · rintro y (rfl | hy)
    · exact ⟨mapped, plain⟩
    · exact m.typed y hy
  · intro h
    by_cases eq : h = .thread t
    · subst h
      simpa [State.publish] using seen
    · simpa [State.publish, eq] using (m.known h).trans (before h)
  · intro h y hy
    have fromOld (old : y ∈ including P (q h)) :
        (r.publish t x).release y ⊆ including P (push q t x h) := by
      have ne : y ≠ x := fun eq => fresh y (m.available h old) (congrArg Write.rank eq)
      simpa [State.publish, ne] using (m.closed h y old).trans (before h)
    rcases hy with pub | mem
    · exact fromOld (.inl pub)
    rcases push_mem.mp mem with mem | ⟨rfl, rfl⟩
    · exact fromOld (.inr mem)
    · simpa [State.publish] using seen
  · rintro y (eq | hy) z hz
    · subst y
      simp only [State.publish, Function.update_self, Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact le_rfl
      · exact (later z (m.known _ hz)).le
    · have ne : y ≠ x := fun eq => fresh y hy (congrArg Write.rank eq)
      exact m.earlier y hy z (by simpa [State.publish, ne] using hz)

variable [DecidableEq V] {last : Buffered V} {log : List (Event V)}

/-- The ranks are chosen from the *suffix*, before the initial RA past is given. -/
private theorem simulate (path : (tso V).Path b log last) (endEmpty : last.drained) (n : Nat) :
    ∃ q, Ranking n q b.queue ∧ ∀ P r, Matches n q b P r →
      ∃ r', (ra V).Path r log r' ∧ Endpoint r' last.shared := by
  induction path generalizing n with
  | nil b =>
    refine ⟨fun _ => [], ⟨?_, by simp, by simp, by simp⟩, ?_⟩
    · intro h
      cases h <;> simp [entries, endEmpty _]
    intro P r m
    have eq : r.issued = P := by ext x; simp [m.issued]
    exact ⟨r, .nil _, m.control, eq ▸ m.shared⟩
  | silent flush _ ih =>
    change Flush _ _ at flush
    cases flush with
    | @head t a v rest head =>
      obtain ⟨q, rank, run⟩ := ih endEmpty (n+1)
      exact ⟨_, rank.undo_flush head, fun _ r m => run _ r (m.flush ⟨a, v, n⟩ rfl rank)⟩
  | @visible b _ _ _ _ step _ ih =>
    obtain ⟨q, rank, run⟩ := ih endEmpty n
    change TSOStep _ _ _ at step
    cases step with
    | sync empty ok =>
      refine ⟨q, rank, fun P r m => ?_⟩
      obtain ⟨r', tail, endRel⟩ := run P _ (m.sync rank empty ok)
      exact ⟨r', .visible (Step.sync (m.control ▸ ok)) tail, endRel⟩
    | @cell t a k v live typed _ effect =>
      cases k with
      | read w =>
        refine ⟨q, rank, fun P r m => ?_⟩
        have eq : b.view t a = some w := by
          cases he : b.view t a <;> simp_all [Access.effect]
        obtain ⟨src, see⟩ := m.view rank t a
        rw [eq] at see
        have issue : Step r (.cell t a (.read w)) (r.acquire t src) :=
          .read (m.control ▸ live) (by simpa [Access.accepts, m.control] using typed)
            (widen see (m.available _) (m.known _))
        obtain ⟨r', tail, endRel⟩ := run P _ (m.acquire see)
        exact ⟨r', .visible issue tail, endRel⟩
      | alloc | cas =>
        refine ⟨q, rank, fun P r m => ?_⟩
        obtain ⟨issue, matchNext⟩ := m.direct rank rfl live typed effect
        obtain ⟨r', tail, endRel⟩ := run P _ matchNext
        exact ⟨r', .visible issue tail, endRel⟩
      | write w =>
        have eq : w = v ∧ (b.view t a).isSome := by
          cases he : b.view t a <;> simp_all [Access.effect]
        obtain ⟨rfl, mapped⟩ := eq
        obtain ⟨p, i, before, rfl⟩ := rank.undo_store
        refine ⟨p, before, fun P r m => ?_⟩
        obtain ⟨issue, matchNext⟩ := m.store ⟨a, w, i⟩ rank (m.control ▸ live)
          (by simpa [Access.accepts, m.control] using typed) (by rwa [m.mapped before t])
        obtain ⟨r', tail, endRel⟩ := run P _ matchNext
        exact ⟨r', .visible issue tail, endRel⟩

theorem tso_to_ra {s : World V} (path : (tso V).Path s.embed log last) (empty : last.drained) :
    ∃ r, (ra V).Path (initial s) log r ∧ Endpoint r last.shared := by
  obtain ⟨q, rank, run⟩ := simulate path empty 0
  have no (h) : q h = [] := rank.empty (by cases h <;> rfl)
  apply run ∅
  exact ⟨rfl, reflects_empty _, by simp, by simp [initial, no], by simp [initial],
    by simp [initial], by simp [initial], by simp [initial]⟩

end Silmaril.Proofs.SSA.MemoryDialects.History
