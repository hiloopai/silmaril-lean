module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fifo

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso ra)

open MemoryDialects
open MemoryDialects.History (State Write Past)

variable {s : RA.State Nat} {r : State Byte} {tight : Prop}

/-- SSA ranks start at zero. Sail reserves timestamp zero for the initial heap.
With fences the bound can be strict because MFENCE also imports other views. -/
private structure Fits (tight : Prop) (v : RA.View) (p : Past Byte) : Prop where
  upper : ∀ x ∈ p, x.rank + 1 ≤ v x.addr
  attained : tight → ∀ a, v a ≠ 0 → ∃ x ∈ p, x.addr = a ∧ x.rank + 1 = v a

private theorem fits_zero : Fits tight (fun _ => 0) ∅ := by constructor <;> simp

private theorem Fits.le {v : RA.View} {p : Past Byte} (h : Fits True v p) (a k : Nat)
    (bound : ∀ x ∈ p, x.addr = a → x.rank < k) : v a ≤ k := by
  by_cases z : v a = 0
  · simp [z]
  obtain ⟨x, hx, ha, hv⟩ := h.attained trivial a z
  have := bound x hx ha
  omega

private theorem Fits.union {v w : RA.View} {p q : Past Byte}
    (h : Fits tight v p) (g : Fits tight w q) : Fits tight (RA.join w v) (p ∪ q) := by
  constructor
  · rintro x (hx | hx)
    · exact (h.upper x hx).trans (le_max_right _ _)
    · exact (g.upper x hx).trans (le_max_left _ _)
  · intro t a hn
    rcases le_total (w a) (v a) with le | le
    · simp only [RA.join, max_eq_right le] at hn ⊢
      obtain ⟨x, hx, hv⟩ := h.attained t a hn
      exact ⟨x, .inl hx, hv⟩
    · simp only [RA.join, max_eq_left le] at hn ⊢
      obtain ⟨x, hx, hv⟩ := g.attained t a hn
      exact ⟨x, .inr hx, hv⟩

private theorem span_one (a x : Nat) : RA.InSpan a 1 x ↔ x = a := by
  unfold RA.InSpan; omega

private theorem Fits.insert {v : RA.View} {p : Past Byte}
    (h : Fits tight v p) (x : Write Byte) :
    Fits tight (RA.advance v x.addr [x.value] (x.rank + 1)) (insert x p) := by
  constructor
  · rintro y (rfl | hy)
    · simp [RA.advance, span_one]
    · have := h.upper y hy
      simp only [RA.advance, List.length_singleton, span_one]; split <;> omega
  · intro t a hn
    simp only [RA.advance, List.length_singleton, span_one] at hn ⊢
    by_cases ha : a = x.addr ∧ v a ≤ x.rank + 1
    · exact ⟨x, .inl rfl, ha.1.symm, by rw [ite_eq_left ha.1, max_eq_right ha.2]⟩
    have eq : (if a = x.addr then max (v a) (x.rank + 1) else v a) = v a := by
      split <;> omega
    rw [eq] at hn ⊢
    obtain ⟨y, hy, hv⟩ := h.attained t a hn
    exact ⟨y, .inr hy, hv⟩

private structure Match (tight : Prop) (s : RA.State Nat) (r : State Byte) : Prop where
  zero : s.history 0 = some ⟨r.base.heap, fun _ => 0⟩
  msg : ∀ x ∈ r.issued, ∃ v, s.history (x.rank + 1) = some ⟨entryByte x.addr [x.value], v⟩ ∧
    v x.addr = x.rank + 1 ∧ Fits tight v (r.release x)
  cover : ∀ n, s.history (n + 1) ≠ none → ∃ x ∈ r.issued, x.rank = n
  latest : Fits True s.latest r.issued
  view : ∀ t, Fits tight (s.view t) (r.known (.thread t))

private theorem start (w : World) : Match tight (RA.initial w.heap) (History.initial w) :=
  ⟨rfl, by simp [History.initial], by simp [RA.initial], fits_zero, fun _ => fits_zero⟩

private theorem Match.endpoint (h : Match tight s r) :
    History.Endpoint r { r.base with heap := RA.finalMem s } := by
  refine ⟨rfl, fun a => ?_⟩
  by_cases z : s.latest a = 0
  · simp only [RA.finalMem, RA.atView, z, h.zero, Option.bind_some]
    refine ⟨_, .initial ?_⟩
    intro x hx ha
    have := h.latest.upper x hx
    rw [ha, z] at this
    omega
  obtain ⟨x, hx, ha, hv⟩ := h.latest.attained trivial a z
  obtain ⟨v, eq, _⟩ := h.msg x hx
  simp only [RA.finalMem, RA.atView, ← hv, eq, Option.bind_some, entry_one, ha, ↓reduceIte]
  refine ⟨_, .message hx ha ?_⟩
  intro y hy hy'
  have := h.latest.upper y hy
  rw [hy', ← hv] at this
  omega

private theorem Match.fresh (h : Match tight s r) (n : Nat) :
    s.history (n + 1) = none ↔ ∀ x ∈ r.issued, x.rank ≠ n := by
  constructor
  · intro hn x hx eq
    obtain ⟨_, hw, _⟩ := h.msg x hx
    rw [eq, hn] at hw
    contradiction
  · intro hn; by_contra bad
    obtain ⟨x, hx, eq⟩ := h.cover n bad
    exact hn x hx eq

private theorem Match.publish (h : Match tight s r) (t : Nat) (x : Write Byte)
    (fr : s.history (x.rank + 1) = none) (later : s.view t x.addr < x.rank + 1) :
    Match tight (RA.store s t x.addr [x.value] (x.rank + 1)) (r.publish t x) := by
  have seen := (h.view t).insert x
  constructor
  · simpa [RA.store, History.State.publish] using h.zero
  · rintro y (eq | hy)
    · subst y
      refine ⟨RA.advance (s.view t) x.addr [x.value] (x.rank + 1), by simp [RA.store], ?_, ?_⟩
      · simp [RA.advance, span_one, later.le]
      · simpa [History.State.publish] using seen
    · have ne := (h.fresh _).mp fr y hy
      have diff : y ≠ x := fun eq => ne (congrArg Write.rank eq)
      simpa [RA.store, ne, History.State.publish, diff] using h.msg y hy
  · intro n hn
    by_cases eq : n = x.rank
    · exact ⟨x, .inl rfl, eq.symm⟩
    obtain ⟨y, hy, hv⟩ := h.cover n (by simpa [RA.store, eq] using hn)
    exact ⟨y, .inr hy, hv⟩
  · exact h.latest.insert x
  · intro u
    by_cases eq : u = t
    · subst u; simpa [RA.store, History.State.publish] using seen
    · simpa [RA.store, History.State.publish, eq] using h.view u

private theorem Match.read (h : Match tight s r) {src : RA.View} {t a : Nat} {b : Byte}
    {x : Option (Write Byte)}
    (own : s.view t a ≤ src a) (eq : RA.released s (src a) a = src a)
    (seen : Fits tight (RA.join (RA.released s (src a)) (s.view t))
      ((r.acquire t x).known (.thread t))) :
    Match tight (RA.load s t a [b] src) (r.acquire t x) := by
  have v : (RA.load s t a [b] src).view t = RA.join (RA.released s (src a)) (s.view t) := by
    funext z
    by_cases hz : z = a <;> simp [RA.load, RA.acquire, RA.join, span_one, hz, eq, own]
  cases x <;> refine ⟨h.zero, h.msg, h.cover, h.latest, fun u => ?_⟩
  all_goals
    by_cases hu : u = t
    · subst u; rw [v]; exact seen
    · simpa [RA.load, History.State.acquire, hu] using h.view u

private theorem Match.read_zero (h : Match tight s r) {src : RA.View} {t a : Nat} {b : Byte}
    (own : s.view t a ≤ src a) (hz : src a = 0) :
    Match tight (RA.load s t a [b] src) r := by
  have rel : RA.released s (src a) = fun _ => 0 := by simp [hz, RA.released, h.zero]
  refine h.read (x := none) own (by rw [rel, hz]) ?_
  have eq : RA.join (RA.released s (src a)) (s.view t) = s.view t := by
    funext y; simp [rel, RA.join]
  rw [eq]; exact h.view t

private theorem Match.read_msg (h : Match tight s r) {src : RA.View} {t a : Nat} {b : Byte}
    {x : Write Byte} (hx : x ∈ r.issued) (ha : x.addr = a)
    (own : s.view t a ≤ src a) (hk : src a = x.rank + 1) :
    Match tight (RA.load s t a [b] src) (r.acquire t (some x)) := by
  obtain ⟨v, hm, eq, hv⟩ := h.msg x hx
  have rel : RA.released s (src a) = v := by simp [hk, RA.released, hm]
  refine h.read own (by rw [rel, hk, ← ha, eq]) ?_
  simpa [History.State.acquire, rel] using (h.view t).union hv

private theorem simulate {s' : RA.State Nat} {e : Cell} (h : Match False s r)
    (st : RA.Step s (sail e) s') (ok : ready r.base e) :
    ∃ r', History.Step r (ssa e) r' ∧ r'.base = r.base ∧ Match False s' r' := by
  cases e <;> cases st
  case store.store t a b k pos fresh later =>
    cases k with
    | zero => contradiction
    | succ n =>
      let x : Write Byte := ⟨a, b, n⟩
      have own := later a (by simp [RA.InSpan])
      refine ⟨_, .write x ok.1 ok.2.1 ok.2.2 ((h.fresh n).mp fresh) ?_,
        rfl, h.publish t x fresh own⟩
      intro y hy he
      have le := (h.view t).upper y hy
      rw [he] at le
      simp only [x] at le ⊢
      omega
  case load.load t a b src data bounds =>
    have val := (read_one _ _ _).mp data
    have own : s.view t a ≤ src a :=
      (le_max_right _ _).trans (bounds a (by simp [RA.InSpan])).1
    cases hk : src a with
    | zero =>
      have init : r.base.heap a = some b := by simpa [RA.atView, hk, h.zero] using val
      refine ⟨r, .read (src := none) ok.1 ok.2.1 ?_, rfl, h.read_zero own hk⟩
      rw [← init]
      refine .initial (fun x hx ha => ?_)
      have le := (h.view t).upper x hx
      rw [ha] at le
      omega
    | succ n =>
      have hn : s.history (n + 1) ≠ none := by
        intro bad; simp [RA.atView, hk, bad] at val
      obtain ⟨x, hx, rfl⟩ := h.cover n hn
      obtain ⟨_, hm, _⟩ := h.msg x hx
      simp [RA.atView, hk, hm, entry_one] at val
      obtain ⟨rfl, rfl⟩ := val
      refine ⟨_, .read ok.1 ok.2.1 (.message hx rfl ?_), rfl, h.read_msg hx rfl own hk⟩
      intro y hy eq
      have le := (h.view t).upper y hy
      rw [eq] at le
      omega
  case fence.fence t =>
    have live : (r.base.control.thread t).live := ok.1
    refine ⟨r, .sync (c := r.base.control) (by simp [Control.step, live]), rfl,
      h.zero, h.msg, h.cover, h.latest, ?_⟩
    intro u
    by_cases hu : u = t
    · subst u
      simp only [RA.fence, Function.update_self]
      exact ⟨fun x hx => ((h.view t).upper x hx).trans (le_max_left _ _), False.elim⟩
    · simpa [RA.fence, hu] using h.view u

theorem ra_result {w : World} {es : List Cell} {s' : RA.State Nat}
    (run : Execution RA.Step (RA.initial w.heap) (es.map sail) s')
    (ok : ∀ e ∈ es, ready w e) :
    (raObs w).result (es.map ssa) { w with heap := RA.finalMem s' } := by
  suffices ∀ s r, Match False s r → r.base = w → Execution RA.Step s (es.map sail) s' →
      ∃ v, (ra Byte).Path r (es.map ssa) v ∧ History.Endpoint v { w with heap := RA.finalMem s' } from
    this _ _ (start w) rfl run
  clear run
  induction es with
  | nil =>
    intro s r h eq run
    cases run
    exact ⟨r, .nil _, eq ▸ h.endpoint⟩
  | cons e es ih =>
    intro s r h eq run
    cases run with
    | cons st tail =>
      obtain ⟨v, hv, hvw, hm⟩ := simulate h st (eq.symm ▸ ok e (.head _))
      obtain ⟨z, hz, endpt⟩ := ih (fun f hf => ok f (.tail e hf)) _ _ hm (hvw.trans eq) tail
      exact ⟨z, .visible hv hz, endpt⟩

private theorem read_back (h : Match True s r) {t a : Nat} {b : Byte}
    {src : Option (Write Byte)}
    (fromMsg : History.Source r.base.heap r.issued (r.known (.thread t)) a (some b) src) :
    ∃ s', RA.Step s (.load t a [b]) s' ∧ Match True s' (r.acquire t src) := by
  generalize val : some b = z at fromMsg
  cases fromMsg with
  | initial no =>
    have own := (h.view t).le a 0 (fun y hy eq => (no y hy eq).elim)
    refine ⟨_, .load _ _ _ _ (fun _ => 0) ?_ ?_, h.read_zero own rfl⟩
    · apply (read_one _ _ _).mpr
      simpa [RA.atView, h.zero] using val.symm
    · intro y hy
      obtain rfl := (span_one _ _).mp hy
      simpa [RA.acquire, RA.join, RA.released, h.zero] using own
  | @message x hx ha lower =>
    cases Option.some.inj val
    subst a
    obtain ⟨v, hm, eq, _⟩ := h.msg x hx
    have own := (h.view t).le x.addr (x.rank + 1) (fun y hy e => Nat.lt_succ_of_le (lower y hy e))
    refine ⟨_, .load _ _ _ _ (fun _ => x.rank + 1) ?_ ?_, h.read_msg hx rfl own rfl⟩
    · apply (read_one _ _ _).mpr
      simp [RA.atView, hm, entry_one]
    · intro y hy
      rw [(span_one _ _).mp hy]
      simpa [RA.acquire, RA.join, RA.released, hm, eq, own] using h.latest.upper x hx

private theorem recover_one {r' : State Byte} {e : Cell} (h : Match True s r)
    (st : History.Step r (ssa e) r') (no : unfenced e) :
    ∃ s', RA.Step s (sail e) s' ∧ Match True s' r' := by
  cases e with
  | fence => exact no.elim
  | load =>
    cases st with
    | read _ _ src => exact read_back h src
    | direct d _ => cases d
  | store t a v =>
    cases st with
    | direct d _ => cases d
    | write x _ _ _ fr later =>
      have fresh := (h.fresh _).mpr fr
      have own := Nat.lt_succ_of_le ((h.view t).le _ _ later)
      refine ⟨_, .store _ _ _ _ _ (Nat.succ_pos _) fresh ?_, h.publish t x fresh own⟩
      intro y hy; rw [(span_one _ _).mp hy]; exact own

private theorem recover_path {r' : State Byte} {es : List Cell}
    (path : (ra Byte).Path r (es.map ssa) r') (h : Match True s r)
    (no : ∀ e ∈ es, unfenced e) :
    ∃ s', Execution RA.Step s (es.map sail) s' ∧ Match True s' r' := by
  induction es generalizing s r with
  | nil =>
    cases path with
    | nil => exact ⟨s, .nil _, h⟩
    | silent st _ => exact False.elim st
  | cons e es ih =>
    cases path with
    | silent st _ => exact False.elim st
    | visible st rest =>
      obtain ⟨v, hv, hm⟩ := recover_one h st (no e (.head _))
      obtain ⟨z, hz, final⟩ := ih rest hm (fun f hf => no f (.tail e hf))
      exact ⟨z, .cons hv hz, final⟩

theorem ra_recover {w w' : World} {es : List Cell}
    (h : (raObs w).result (es.map ssa) w') (no : ∀ e ∈ es, unfenced e) :
    ∃ s, Execution RA.Step (RA.initial w.heap) (es.map sail) s ∧ RA.finalMem s = w'.heap := by
  obtain ⟨r, path, endpt⟩ := h
  obtain ⟨z, run, hm⟩ := recover_path path (start w) no
  have eq := History.Endpoint.unique (History.reachable_valid path) hm.endpoint endpt
  exact ⟨z, run, congrArg MemoryDialects.World.heap eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs
