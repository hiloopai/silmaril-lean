module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Clock
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Laws

/-!
Replay the numbered execution forwards. The shared front and each thread's
FIFO overlay bound the release views of all messages visible there. This
is what makes a single acquire from several different sources possible.
-/

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T : Type} {r r' : State T} {g g' : View} {k : Nat} {m : Mem}

private def bump (v : View) (w : Slot) : View :=
  advance v w.entry.1 w.entry.2 w.time

private def overlay (v : View) (ws : List Slot) : View := ws.foldl bump v

private theorem bump_le (h : g ≤ g') (w : Slot) : bump g w ≤ bump g' w := by
  intro x
  unfold bump advance
  split
  · exact max_le_max (h x) le_rfl
  · exact h x

private theorem le_bump (g : View) (w : Slot) : g ≤ bump g w :=
  fun _ => advance_mono ..

private theorem bump_bound (h : ∀ x, g x ≤ k) (w : Slot) (hw : k ≤ w.time) :
    ∀ x, bump g w x ≤ w.time := by
  intro x
  have := (h x).trans hw
  simp [bump, advance, this]
  split <;> omega

private theorem overlay_le (h : g ≤ g') (ws : List Slot) : overlay g ws ≤ overlay g' ws := by
  induction ws generalizing g g' with
  | nil => exact h
  | cons w _ ih => exact ih (bump_le h w)

private theorem le_overlay (g : View) (ws : List Slot) : g ≤ overlay g ws := by
  induction ws generalizing g with
  | nil => exact le_rfl
  | cons w _ ih => exact (le_bump g w).trans (ih _)

private theorem overlay_lt (ws : List Slot) (hg : ∀ x, g x < k)
    (hw : ∀ w ∈ ws, w.time < k) : ∀ x, overlay g ws x < k := by
  induction ws generalizing g with
  | nil => exact hg
  | cons w ws ih =>
    rw [List.forall_mem_cons] at hw
    apply ih (g := bump g w) _ hw.2
    intro x
    have := hg x
    unfold bump advance
    split <;> omega

-- A front specifies both the data and an upper bound on everything
-- that could be imported by reading from that data.
private structure Front (r : State T) (g : View) (m : Mem) : Prop where
  live : ∀ x, r.history (g x) ≠ none
  data : atView r g = m
  past : ∀ y, released r (g y) ≤ g
  bound : g ≤ r.latest

private structure Issued (r : State T) (g : View) (w : Slot) : Prop where
  msg : r.history w.time = some ⟨entryByte w.entry.1 w.entry.2, released r w.time⟩
  past : released r w.time ≤ bump g w
  bound : ∀ x, InSpan w.entry.1 w.entry.2.length x → w.time ≤ r.latest x

private def Queue (r : State T) (g : View) : List Slot → Prop
  | [] => True
  | w :: ws => Issued r g w ∧ Queue r (bump g w) ws

private theorem Front.push (h : Front r g m) {w : Slot} (hw : Issued r g w)
    (late : ∀ x, g x ≤ w.time) :
    Front r (bump g w) (writeMem m w.entry.1 w.entry.2) := by
  have eq (x : Nat) : bump g w x =
      if InSpan w.entry.1 w.entry.2.length x then w.time else g x := by
    simp [bump, advance, late]
  constructor
  · intro x
    rw [eq]
    split
    · rw [hw.msg]; exact Option.some_ne_none _
    · exact h.live x
  · funext x
    unfold atView writeMem
    rw [eq]
    split
    · rw [hw.msg]
      cases hb : entryByte w.entry.1 w.entry.2 x with
      | none => exact ((entry_none ..).mp hb ‹_›).elim
      | some b => simp [hb]
    · rw [(entry_none ..).mpr ‹_›]
      exact congrFun h.data x
  · intro y
    rw [eq]
    split
    · exact hw.past
    · exact (h.past y).trans (le_bump g w)
  · intro x
    rw [eq]
    split
    · exact hw.bound x ‹_›
    · exact h.bound x

private def bytes (m : Mem) (ws : List Slot) : Mem :=
  fun x => (readBufByte x (ws.map Slot.entry)).or (m x)

private theorem bytes_cons (m : Mem) (w : Slot) (ws : List Slot) :
    bytes m (w :: ws) = bytes (writeMem m w.entry.1 w.entry.2) ws := by
  funext x
  simp only [bytes, List.map_cons, readBufByte, writeMem]
  cases readBufByte x (ws.map Slot.entry) <;> rfl

private theorem Front.buffer (ws : List Slot) (h : Front r g m) (hg : ∀ x, g x ≤ k)
    (ord : Ordered k ws) (queue : Queue r g ws) :
    Front r (overlay g ws) (bytes m ws) := by
  induction ws generalizing k g m with
  | nil => exact h
  | cons w ws ih =>
    have lt := ord.1 w (List.mem_cons_self ..)
    rw [bytes_cons]
    exact ih (h.push queue.1 (fun x => (hg x).trans lt.le)) (bump_bound hg w lt.le)
      (List.pairwise_cons.mp ord.2) queue.2

-- Stores preserve existing messages and can only increase latest.
private structure Extends (r r' : State T) : Prop where
  kept : ∀ n, r.history n ≠ none → r'.history n = r.history n
  bound : r.latest ≤ r'.latest

private theorem Front.extend (h : Front r g m) (ext : Extends r r') : Front r' g m := by
  have kept (x : Nat) := ext.kept (g x) (h.live x)
  constructor
  · intro x; rw [kept]; exact h.live x
  · funext x
    simp only [atView, kept]
    exact congrFun h.data x
  · intro y
    simp only [released, kept]
    exact h.past y
  · exact h.bound.trans ext.bound

private theorem Queue.extend {ws : List Slot} (h : Queue r g ws)
    (ext : Extends r r') (up : g ≤ g') : Queue r' g' ws := by
  induction ws generalizing g g' with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨hw, tail⟩ := h
    have kept := ext.kept w.time (by rw [hw.msg]; exact Option.some_ne_none _)
    have rel : released r' w.time = released r w.time := by simp only [released, kept]
    refine ⟨⟨?_, ?_, fun x hx => (hw.bound x hx).trans (ext.bound x)⟩,
      ih tail (bump_le up w)⟩
    · rw [kept, rel]; exact hw.msg
    · rw [rel]; exact hw.past.trans (bump_le up w)

private theorem Queue.append {ws : List Slot} {w : Slot} (h : Queue r g ws)
    (hw : Issued r (overlay g ws) w) : Queue r g (ws ++ [w]) := by
  induction ws generalizing g with
  | nil => exact ⟨hw, trivial⟩
  | cons _ _ ih => exact ⟨h.1, ih h.2 hw⟩

-- All future timestamps in the history belong to outstanding stores.
-- Every latest byte is bounded by a shared or local front. On drainage
-- the latter collapse to the shared front, giving exact endpoint data.
private structure Match (k : Nat) (m : Mem) (b : Buffers T) (r : State T) (g : View) : Prop where
  shared : Front r g m
  clock : ∀ x, g x ≤ k
  queue : ∀ t, Queue r g (b t)
  thread : ∀ t, r.view t ≤ overlay g (b t)
  barrier : r.fenceView ≤ g
  future : ∀ n, r.history n ≠ none → k < n → ∃ t w, w ∈ b t ∧ w.time = n
  latest : ∀ x, r.latest x ≤ g x ∨ ∃ t, r.latest x ≤ overlay g (b t) x

variable {b : Buffers T}

private theorem Match.start (m : Mem) :
    Match 0 m (fun _ : T => []) (initial m) (fun _ => 0) := by
  refine ⟨⟨by simp [initial], rfl, fun _ => le_rfl, le_rfl⟩, fun _ => le_rfl,
    fun _ => trivial, fun _ => le_rfl, le_rfl, ?_, fun _ => .inl le_rfl⟩
  intro n live pos
  simp [initial, pos.ne'] at live

private theorem Match.finish (h : Match k m (fun _ => []) r g) : finalMem r = m := by
  have eq : r.latest = g := by
    funext x
    apply le_antisymm _ (h.shared.bound x)
    rcases h.latest x with le | ⟨_, le⟩ <;> exact le
  rw [finalMem, eq, h.shared.data]

private theorem Match.move (h : Match k m b r g) (hist : r'.history = r.history)
    (lt : r'.latest = r.latest) (thread : ∀ t, r'.view t ≤ overlay g (b t))
    (barrier : r'.fenceView ≤ g) : Match k m b r' g := by
  have ext : Extends r r' := ⟨fun n _ => congrFun hist n, le_of_eq lt.symm⟩
  exact ⟨h.shared.extend ext, h.clock, fun t => (h.queue t).extend ext le_rfl, thread, barrier,
    hist ▸ h.future, lt ▸ h.latest⟩

variable [DecidableEq T]

private theorem Match.read (h : Match k m b r g) {t : T} {a : Nat} {bs : List Byte}
    (ord : Ordered k (b t)) (data : readView (erase m b) t a bs.length = some bs) :
    ∃ u, Step r (.load t a bs) u ∧ Match k m b u g := by
  let src := overlay g (b t)
  have front := h.shared.buffer (b t) h.clock ord (h.queue t)
  have acq (x : Nat) : acquire r src (r.view t) a bs.length x ≤ src x :=
    acquire_le _ _ _ _ _ _ _ (h.thread t x) (fun y _ => front.past y x)
  refine ⟨load r t a bs src, .load _ _ _ _ _ ?_ (fun x _ => ⟨acq x, front.bound x⟩),
    h.move rfl rfl ?_ h.barrier⟩
  · rw [front.data]; exact data
  · intro j x
    by_cases ht : j = t
    · subst j
      simp only [load, Function.update_self]
      split
      · exact le_rfl
      · exact acq x
    · simpa [load, ht] using h.thread j x

private theorem Match.fenced (h : Match k m b r g) {t : T} (empty : b t = []) :
    Match k m b (fence r t) g := by
  have v := h.thread t
  rw [empty] at v
  have upper : join (r.view t) r.fenceView ≤ g := fun x => max_le (v x) (h.barrier x)
  refine h.move rfl rfl ?_ upper
  intro j
  by_cases ht : j = t
  · simpa [ht, fence, empty, overlay] using upper
  · simpa [ht, fence] using h.thread j

private theorem Match.flush {t : T} {a : Nat} {bs : List Byte}
    (h : Match k m (Function.update b t (⟨k + 1, (a, bs)⟩ :: b t)) r g) :
    Match (k + 1) (writeMem m a bs) b r (advance g a bs (k + 1)) := by
  let w : Slot := ⟨k + 1, (a, bs)⟩
  let old := Function.update b t (w :: b t)
  change Match k m old r g at h
  change Match _ _ _ _ (bump g w)
  have ht : old t = w :: b t := Function.update_self ..
  have queue := h.queue t
  rw [ht] at queue
  have up := le_bump g w
  have grow (j : T) : overlay g (old j) ≤ overlay (bump g w) (b j) := by
    by_cases eq : j = t
    · subst j
      rw [ht]
      exact le_rfl
    · simp only [old, Function.update_of_ne eq]
      exact overlay_le up _
  refine ⟨h.shared.push queue.1 (fun x => (h.clock x).trans (Nat.le_succ k)),
    bump_bound h.clock w (Nat.le_succ k), ?_, fun j => (h.thread j).trans (grow j),
    h.barrier.trans up, ?_, ?_⟩
  · intro j
    by_cases eq : j = t
    · subst j; exact queue.2
    · have q := h.queue j
      simp only [old, Function.update_of_ne eq] at q
      exact q.extend ⟨fun _ _ => rfl, le_rfl⟩ up
  · intro n live later
    obtain ⟨j, v, mem, time⟩ := h.future n live (by omega)
    refine ⟨j, v, ?_, time⟩
    by_cases eq : j = t
    · subst j
      rw [ht, List.mem_cons] at mem
      rcases mem with rfl | mem
      · change k + 1 = n at time
        omega
      · exact mem
    · simpa [old, eq] using mem
  · intro x
    rcases h.latest x with le | ⟨j, le⟩
    · exact .inl (le.trans (up x))
    · exact .inr ⟨j, le.trans (grow j x)⟩

private theorem Match.write (h : Match k m b r g) {t : T} (w : Slot) (later : k < w.time)
    (last : ∀ v ∈ b t, v.time < w.time) (free : ∀ j v, v ∈ b j → v.time ≠ w.time) :
    ∃ u, Step r (.store t w.entry.1 w.entry.2) u ∧
      Match k m (Function.update b t (b t ++ [w])) u g := by
  let u := store r t w.entry.1 w.entry.2 w.time
  let new := Function.update b t (b t ++ [w])
  have fresh : r.history w.time = none := by
    by_contra live
    obtain ⟨j, v, hv, eq⟩ := h.future w.time live later
    exact free j v hv eq
  have lt := overlay_lt (b t) (fun x => (h.clock x).trans_lt later) last
  have step : Step r (.store t w.entry.1 w.entry.2) u :=
    .store _ _ _ _ _ (by omega) fresh (fun x _ => (h.thread t x).trans_lt (lt x))
  refine ⟨u, step, ?_⟩
  change Match k m new u g
  have ext : Extends r u := by
    refine ⟨?_, fun x => latest_mono step x⟩
    intro n live
    have ne : n ≠ w.time := fun eq => live (eq ▸ fresh)
    simp [u, store, ne]
  have ht : new t = b t ++ [w] := Function.update_self ..
  have endView : overlay g (new t) = bump (overlay g (b t)) w := by
    simp [ht, overlay]
  have grow (j : T) : overlay g (b j) ≤ overlay g (new j) := by
    by_cases eq : j = t
    · subst j; rw [endView]; exact le_bump _ w
    · simp [new, eq]
  have msg : Issued u (overlay g (b t)) w := by
    constructor
    · simp [u, store, released]
    · simpa [u, released, store, bump] using bump_le (h.thread t) w
    · intro x hx
      simp [u, store, advance, ite_eq_left hx]
  refine ⟨h.shared.extend ext, h.clock, ?_, ?_, h.barrier, ?_, ?_⟩
  · intro j
    have q := (h.queue j).extend ext le_rfl
    by_cases eq : j = t
    · subst j; rw [ht]; exact q.append msg
    · simpa [new, eq] using q
  · intro j
    by_cases eq : j = t
    · subst j
      rw [endView]
      simpa [u, store, bump] using bump_le (h.thread t) w
    · simpa [u, store, new, eq] using h.thread j
  · intro n live hn
    by_cases eq : n = w.time
    · exact ⟨t, w, by simp [ht], eq.symm⟩
    · simp only [u, store, Function.update_of_ne eq] at live
      obtain ⟨j, v, hv, he⟩ := h.future n live hn
      refine ⟨j, v, ?_, he⟩
      by_cases hj : j = t
      · subst j; simp [ht, hv]
      · simpa [new, hj] using hv
  · intro x
    by_cases eq : u.latest x = r.latest x
    · rw [eq]
      rcases h.latest x with le | ⟨j, le⟩
      · exact .inl le
      · exact .inr ⟨j, le.trans (grow j x)⟩
    · refine .inr ⟨t, ?_⟩
      rw [endView]
      change bump r.latest w x ≠ r.latest x at eq
      change bump r.latest w x ≤ bump (overlay g (b t)) w x
      unfold bump advance at eq ⊢
      split at eq
      · rename_i hx
        rw [ite_eq_left hx, ite_eq_left hx]
        omega
      · exact (eq rfl).elim

private theorem replay {es : List (XEvent T)} {u : Mem} (path : Tagged k m b es u)
    (h : Match k m b r g) : ∃ v, Execution Step r es v ∧ finalMem v = u := by
  induction path generalizing g r with
  | done => exact ⟨r, .nil _, h.finish⟩
  | load ord data _ ih =>
    obtain ⟨s, step, next⟩ := h.read ord data
    obtain ⟨v, run, eq⟩ := ih next
    exact ⟨v, .cons step run, eq⟩
  | store w later last free _ ih =>
    obtain ⟨s, step, next⟩ := h.write w later last free
    obtain ⟨v, run, eq⟩ := ih next
    exact ⟨v, .cons step run, eq⟩
  | fence empty _ ih =>
    obtain ⟨v, run, eq⟩ := ih (h.fenced empty)
    exact ⟨v, .cons (.fence ..) run, eq⟩
  | flush _ ih => exact ih h.flush

/-- Exact simulation for the successful instruction fragment of byte TSO. -/
public theorem tso_execution {es : List (XEvent T)} {v : XState T}
    (h : Execution XWeakStep (xembed m) es v) (empty : ∀ t, v.buffer t = [])
    (ordinary : ∀ t a xs ys, .rmw t a xs ys ∉ es) :
    ∃ s, Execution Step (initial m) es s ∧ finalMem s = v.memory :=
  replay (tagged h empty ordinary) (Match.start m)

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs
