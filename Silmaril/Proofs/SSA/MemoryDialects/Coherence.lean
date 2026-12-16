module

public import Silmaril.SSA.MemoryDialects.History.Defs
import Silmaril.SSA.MemoryDialects.Race.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Projection
import Silmaril.Proofs.SSA.MemoryDialects.Buffer

/-! Matching a conflict-free release/acquire execution in schedule order. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.History
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.History

variable {V : Type} {r r' : State V} {a t : Nat} {v : V}

private theorem agree {o o' : Option V} {src src' : Option (Write V)} (valid : Valid r)
    (one : Source r.base.heap r.issued r.issued a o src)
    (two : Source r.base.heap r.issued r.issued a o' src') : o = o' := by
  cases one <;> cases two
  case initial.initial => rfl
  case initial.message no x hx eq _ => exact (no x hx eq).elim
  case message.initial x hx eq _ no => exact (no x hx eq).elim
  case message.message x hx ex mx y hy ey my =>
    rw [valid.unique x hx y hy (Nat.le_antisymm (my x hx ex) (mx y hy ey))]

theorem endpoint_unique (valid : Valid r) {s s' : World V} (one : Endpoint r s)
    (two : Endpoint r s') : s = s' := by
  refine congrArg₂ World.mk ?_ (one.1.symm.trans two.1)
  funext a
  obtain ⟨_, h⟩ := one.2 a
  obtain ⟨_, h'⟩ := two.2 a
  exact agree valid h h'

theorem mapped (valid : Valid r) {s : World V} (e : Endpoint r s) (a : Nat) :
    (s.heap a).isSome = (r.base.heap a).isSome := by
  obtain ⟨_, h⟩ := e.2 a
  generalize s.heap a = o at h ⊢
  cases h with
  | initial => rfl
  | message hx eq => subst a; exact (valid.typed _ hx).1.symm

variable [DecidableEq V] {log : List (Event V)} {e : Event V} {s : World V}

theorem direct_miss (valid : Valid r) {k : Access V} (drains : k.drains)
    (typed : k.accepts (r.base.control.atomic a)) (he : k.effect (r.base.heap a) = some v) :
    ∀ x ∈ r.issued, x.addr ≠ a := by
  rintro x hx rfl
  obtain ⟨existsCell, ordinary⟩ := valid.typed x hx
  cases k with
  | read | write => contradiction
  | cas => simp [Access.accepts, ordinary] at typed
  | alloc => cases eq : r.base.heap x.addr <;> simp [eq, Access.effect] at he existsCell

private theorem valid_step (valid : Valid r) (step : Step r e r') : Valid r' := by
  cases step with
  | @read t a v src live typed see =>
    cases src with
    | none => exact valid
    | some x =>
      have hx : x ∈ r.issued := by
        generalize some v = val at see
        cases see; assumption
      refine ⟨valid.unique, valid.typed, ?_, valid.release⟩
      intro h
      by_cases eq : h = .thread t
      · simpa [State.acquire, eq] using Set.union_subset (valid.known (.thread t)) (valid.release _ hx).2
      · simpa [State.acquire, eq] using valid.known h
  | direct drains act =>
    cases act with
    | cell _ typed he =>
      refine ⟨valid.unique, ?_, valid.known, valid.release⟩
      intro x hx
      simpa [World.put, direct_miss valid drains typed he x hx] using valid.typed x hx
  | @sync t op c ok =>
    refine ⟨valid.unique, ?_, ?_, valid.release⟩
    · simpa [State.sync, control_atomic ok] using valid.typed
    intro h
    cases edge : op.link t with
    | none => simpa [State.sync, edge] using valid.known h
    | some pair =>
      obtain ⟨src, dst⟩ := pair
      by_cases eq : h = dst
      · simpa [State.sync, edge, eq] using Set.union_subset (valid.known dst) (valid.known src)
      · simpa [State.sync, edge, eq] using valid.known h
  | @write t x _ ordinary existsCell fresh _ =>
    have sub (h) : r.known h ⊆ insert x r.issued :=
      (valid.known h).trans (Set.subset_insert ..)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro y (ey | hy) z (ez | hz) eq
      · exact ey.trans ez.symm
      · subst y; exact (fresh z hz eq.symm).elim
      · subst z; exact (fresh y hy eq).elim
      · exact valid.unique _ hy _ hz eq
    · rintro y (rfl | hy)
      · exact ⟨existsCell, ordinary⟩
      · exact valid.typed y hy
    · intro h
      by_cases eq : h = .thread t
      · simpa [State.publish, eq] using Set.insert_subset_insert (a := x) (valid.known (.thread t))
      · simpa [State.publish, eq] using sub h
    · rintro y (eq | hy)
      · subst y
        simp [State.publish, Set.insert_subset_iff, sub]
      · have ne : y ≠ x := fun eq => fresh y hy (congrArg Write.rank eq)
        obtain ⟨self, all⟩ := valid.release y hy
        simpa [State.publish, ne] using And.intro self (all.trans (Set.subset_insert x _))

omit [DecidableEq V] in
private theorem init_valid (s : World V) : Valid (initial s) :=
  ⟨by simp [initial], by simp [initial], by simp [initial], by simp [initial]⟩

private theorem valid_path (path : (ra V).Path r log r') (valid : Valid r) : Valid r' := by
  induction path with
  | nil => exact valid
  | silent bad => exact False.elim bad
  | visible step _ ih => exact ih (valid_step valid step)

theorem reachable_valid (path : (ra V).Path (initial s) log r) : Valid r :=
  valid_path path (init_valid s)

/-- Every future ordinary access to an issued write's address must have it
in its causal past. Keep the holders reached along the visible prefix. -/
private def Future (r : State V) (log : List (Event V)) : Prop :=
  ∀ x ∈ r.issued, ∃ seen, (∀ h ∈ seen, x ∈ r.known h) ∧ ordered .conflicts x.addr true seen log

omit [DecidableEq V] in
private theorem must_know {k : Access V} (next : Future r (.cell t a k :: log)) (plain : k.ordinary) :
    ∀ x ∈ r.issued, x.addr = a → x ∈ r.known (.thread t) := by
  intro x hx eq
  obtain ⟨seen, all, ok⟩ := next x hx
  simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact all _ (ok.1 eq plain rfl)

private theorem future_step (next : Future r (e :: log)) (free : raceFree .conflicts (e :: log))
    (step : Step r e r') : Future r' log := by
  have keep {k : Access V} {a t} (next : Future r (.cell t a k :: log)) : Future r log := by
    intro x hx
    obtain ⟨seen, all, ok⟩ := next x hx
    simp only [ordered, Bool.and_eq_true] at ok
    exact ⟨seen, all, ok.2⟩
  cases step with
  | direct => exact keep next
  | @read t a v src =>
    cases src with
    | none => exact keep next
    | some y =>
      intro x hx
      obtain ⟨seen, all, ok⟩ := keep next x hx
      refine ⟨seen, fun h mem => ?_, ok⟩
      have old := all h mem
      by_cases eq : h = .thread t <;> simp_all [State.acquire]
  | @write t y =>
    rintro x (eq | hx)
    · subst x
      simp only [raceFree, Bool.and_eq_true, decide_eq_true_eq] at free
      exact ⟨[.thread t], by simp [State.publish], free.1 rfl⟩
    obtain ⟨seen, all, ok⟩ := keep next x hx
    refine ⟨seen, fun h mem => ?_, ok⟩
    have old := all h mem
    by_cases eq : h = .thread t <;> simp_all [State.publish]
  | @sync t op c =>
    intro x hx
    obtain ⟨seen, all, ok⟩ := next x hx
    refine ⟨spread seen t op, fun h mem => ?_, ok⟩
    cases edge : op.link t with
    | none => simpa [State.sync, edge] using all h (by simpa [spread, edge] using mem)
    | some pair =>
      obtain ⟨src, dst⟩ := pair
      by_cases eq : h = dst <;> by_cases send : src ∈ seen <;>
        simp_all [spread, State.sync]

omit [DecidableEq V] in
private theorem current {val : Option V} {src : Option (Write V)}
    (see : Source r.base.heap r.issued (r.known (.thread t)) a val src)
    (all : ∀ x ∈ r.issued, x.addr = a → x ∈ r.known (.thread t)) :
    Source r.base.heap r.issued r.issued a val src := by
  cases see with
  | initial no => exact .initial (fun x hx eq => no x (all x hx eq) eq)
  | message has eq max => exact .message has eq (fun x hx ex => max x (all x hx ex) ex)

private theorem sc_step (step : Step r e r') (valid : Valid r)
    (next : Future r (e :: log)) (endRel : Endpoint r s) :
    ∃ s', SCStep s e s' ∧ Endpoint r' s' := by
  rcases endRel with ⟨ctrl, ref⟩
  cases step with
  | sync ok => exact ⟨_, .sync (ctrl ▸ ok), rfl, ref⟩
  | @read t a v src live typed see =>
    obtain ⟨_, latest⟩ := ref a
    have eq := agree valid latest (current see (must_know next rfl))
    refine ⟨s.put a v, .cell (ctrl ▸ live) (by simp [Access.accepts, ← ctrl, typed])
      (by simp [Access.effect, eq]), ?_⟩
    have same : s.put a v = s := by simp [World.put, ← eq]
    rw [same]
    cases src <;> exact ⟨ctrl, ref⟩
  | @write t x live typed existsCell _ bound =>
    have has : (s.heap x.addr).isSome := (mapped valid ⟨ctrl, ref⟩ x.addr).trans existsCell
    obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp has
    exact ⟨s.put x.addr x.value, .cell (ctrl ▸ live) (by simp [Access.accepts, ← ctrl, typed])
      (by simp [Access.effect, eq]), ctrl,
      reflects_insert ref x (fun y hy same => (bound y (must_know next rfl y hy same) same).le)⟩
  | @direct s' t a k drains act =>
    cases act with
    | cell live typed he =>
      have miss := direct_miss valid drains typed he
      obtain ⟨_, latest⟩ := ref a
      rw [← source_empty latest miss] at he
      exact ⟨_, .cell (ctrl ▸ live) (ctrl ▸ typed) he, ctrl, reflects_direct ref miss _⟩

private theorem reverse (path : (ra V).Path r log r') (free : raceFree .conflicts log)
    (valid : Valid r) (next : Future r log) (endRel : Endpoint r s) :
    ∃ s', (sc V).Path s log s' ∧ Endpoint r' s' := by
  induction path generalizing s with
  | nil => exact ⟨s, .nil _, endRel⟩
  | silent bad => exact False.elim bad
  | @visible r _ _ es e step _ ih =>
    obtain ⟨s', one, rel⟩ := sc_step step valid next endRel
    have tailFree : raceFree .conflicts es := by
      cases e <;> simp [raceFree] at free <;> grind
    obtain ⟨last, tail, matched⟩ := ih tailFree (valid_step valid step) (future_step next free step) rel
    exact ⟨last, .visible one tail, matched⟩

theorem raceFree_ra (path : (ra V).Path (initial s) log r) (free : ¬ Race .conflicts log) :
    ∃ s', (sc V).Path s log s' ∧ Endpoint r s' :=
  reverse path ((raceFree_iff ..).mpr free) (init_valid s) (by simp [Future, initial])
    ⟨rfl, reflects_empty _⟩

end Silmaril.Proofs.SSA.MemoryDialects.History
