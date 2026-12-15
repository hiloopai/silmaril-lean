module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Clock
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Laws

/-!
Replay the numbered execution forwards. The shared front and each thread's
FIFO overlay bound the release views of all messages visible there. This
is what makes a single acquire from several different sources possible.
-/

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation

open RA.Proofs

open Silmaril.X86.MemoryModel.Tso Simulation

variable {T : Type} {r r' : State T} {g g' : View} {k : Nat} {m : Mem}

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

-- The following lemmas let a scheduler interleave new requests with
-- arbitrary ordinary instructions and environment ticks.
omit [DecidableEq T] in
public theorem Proofs.stutter {s : XState T} : Move s s Eq :=
  fun k => ⟨k, fun b hb => ⟨b, hb, fun r g h => ⟨r, g, h, le_rfl, rfl⟩⟩⟩

omit [DecidableEq T] in
public theorem Proofs.compose {s v u : XState T} {p q rel : State T → State T → Prop}
    (first : Move s v p) (next : Move v u q)
    (combine : ∀ x y z, p x y → q y z → rel x z) : Move s u rel := by
  intro k
  obtain ⟨l, hl⟩ := first k
  obtain ⟨n, hn⟩ := next l
  refine ⟨n, fun c hc => ?_⟩
  obtain ⟨d, hd, second⟩ := hn c hc
  obtain ⟨b, hb, start⟩ := hl d hd
  refine ⟨b, hb, fun r g h => ?_⟩
  obtain ⟨r', g', h', up, h₁⟩ := start r g h
  obtain ⟨r'', g'', h'', up', h₂⟩ := second r' g' h'
  exact ⟨r'', g'', h'', up.trans up', combine _ _ _ h₁ h₂⟩

public theorem Proofs.flush {s u : XState T} (h : XFlush s u) : Move s u Eq := by
  cases h with
  | head t a bs rest eq =>
    intro k
    refine ⟨k + 1, fun c hc => ⟨_, undo_flush s t a bs rest eq hc, ?_⟩⟩
    exact fun r g h => ⟨r, _, h.flush, fun x => advance_mono g a bs (k + 1) x, rfl⟩

public theorem Proofs.flushes {s u : XState T} (h : XFlushes s u) : Move s u Eq := by
  induction h with
  | refl => exact Proofs.stutter
  | tail _ step ih => exact Proofs.compose ih (Proofs.flush step) (fun _ _ _ => Eq.trans)

private theorem instruction {s u : XState T} {e : XEvent T} (h : XStep s e u)
    (ok : ∀ t a xs ys, e ≠ .rmw t a xs ys) : Move s u (fun r r' => Step r e r') := by
  intro k
  refine ⟨k, fun c hc => ?_⟩
  cases h with
  | rmw => exact (ok _ _ _ _ rfl).elim
  | load t a bs data =>
    refine ⟨c, hc, fun r g h => ?_⟩
    obtain ⟨v, step, hv⟩ := h.read (hc.valid.ordered t) (hc.erased.symm ▸ data)
    exact ⟨v, g, hv, le_rfl, step⟩
  | fence t empty =>
    have hb := (congrArg (fun s => s.buffer t) hc.erased).trans empty
    exact ⟨c, hc, fun r g h =>
      ⟨_, g, h.fenced (List.map_eq_nil_iff.mp hb), le_rfl, .fence ..⟩⟩
  | store t a bs =>
    obtain ⟨b, w, hb, entry, back, later, last, free⟩ := undo_store _ _ _ _ hc
    refine ⟨b, hb, fun r g h => ?_⟩
    obtain ⟨v, step, hv⟩ := h.write w later last free
    rw [back] at hv
    exact ⟨v, g, hv, le_rfl, by simpa [entry] using step⟩

public theorem Proofs.ordinary {s u : XState T} {e : XEvent T} (h : XWeakStep s e u)
    (ok : ∀ t a xs ys, e ≠ .rmw t a xs ys) : Move s u (fun r r' => Step r e r') := by
  obtain ⟨x, y, pre, instr, post⟩ := h
  have mid : Move x u (fun r r' => Step r e r') :=
    Proofs.compose (instruction instr ok) (Proofs.flushes post) (fun _ _ _ st eq => eq ▸ st)
  exact Proofs.compose (Proofs.flushes pre) mid (fun _ _ _ eq st => eq ▸ st)

private theorem execution {s u : XState T} {es : List (XEvent T)}
    (h : Execution XWeakStep s es u) (ok : ∀ t a xs ys, .rmw t a xs ys ∉ es) :
    Move s u (fun r r' => Execution Step r es r') := by
  induction h with
  | nil =>
    exact fun k => ⟨k, fun b hb => ⟨b, hb, fun r g h => ⟨r, g, h, le_rfl, .nil _⟩⟩⟩
  | cons st _ ih =>
    have start := Proofs.ordinary st (fun t a xs ys eq => ok t a xs ys (by simp [eq]))
    exact Proofs.compose start (ih (fun t a xs ys mem => ok t a xs ys (List.mem_cons_of_mem _ mem)))
      (fun _ _ _ h rest => .cons h rest)

omit [DecidableEq T] in
public theorem Proofs.empty_fit {s : XState T} (empty : ∀ t, s.buffer t = []) (k : Nat) :
    Fits k (fun _ => []) s := by
  refine ⟨?_, ⟨by simp [Ordered], by simp⟩⟩
  unfold erase
  congr 1
  exact funext fun j => (empty j).symm

omit [DecidableEq T] in
public theorem Proofs.initial_match (fit : Fits 0 b (xembed m)) :
    Match 0 m b (initial m) (fun _ => 0) := by
  have eq : b = fun _ => [] := funext fun t =>
    List.map_eq_nil_iff.mp (congrArg (fun s => s.buffer t) fit.erased)
  rw [eq]
  exact Match.start m

omit [DecidableEq T] in
public theorem Proofs.drained_match {s : XState T} (fit : Fits k b s)
    (h : Match k s.memory b r g) (empty : ∀ t, s.buffer t = []) : finalMem r = s.memory := by
  have eq : b = fun _ => [] := funext fun t =>
    List.map_eq_nil_iff.mp ((congrArg (fun s => s.buffer t) fit.erased).trans (empty t))
  rw [eq] at h
  exact h.finish

/-- Exact simulation for the successful instruction fragment of byte TSO. -/
public theorem _root_.Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs.tso_execution
    {es : List (XEvent T)} {v : XState T}
    (h : Execution XWeakStep (xembed m) es v) (empty : ∀ t, v.buffer t = [])
    (ordinary : ∀ t a xs ys, .rmw t a xs ys ∉ es) :
    ∃ s, Execution Step (initial m) es s ∧ finalMem s = v.memory := by
  obtain ⟨l, replay⟩ := execution h ordinary 0
  obtain ⟨b, hb, run⟩ := replay _ (Proofs.empty_fit empty l)
  obtain ⟨s, _, hs, _, path⟩ := run _ _ (Proofs.initial_match hb)
  exact ⟨s, path, hs.finish⟩

omit [DecidableEq T] in
public theorem Proofs.empty_thread {s : XState T} {t : T} (fit : Fits k b s)
    (h : Match k s.memory b r g) (empty : s.buffer t = []) : r.view t ≤ g := by
  have eq : b t = [] := List.map_eq_nil_iff.mp
    ((congrArg (fun s => s.buffer t) fit.erased).trans empty)
  simpa [eq, overlay] using h.thread t

private theorem overlay_clear (ws : List Slot) (x : Nat)
    (clear : ∀ w ∈ ws, ¬ InSpan w.entry.1 w.entry.2.length x) : overlay g ws x = g x := by
  induction ws generalizing g with
  | nil => rfl
  | cons w ws ih =>
    rw [List.forall_mem_cons] at clear
    change overlay (bump g w) ws x = g x
    rw [ih clear.2]
    simp [bump, advance, clear.1]

omit [DecidableEq T] in
public theorem Proofs.clear_byte {s : XState T} {x : Nat} (fit : Fits k b s)
    (h : Match k s.memory b r g) (clear : Clear s x) :
    r.latest x = g x ∧ finalMem r x = s.memory x := by
  have eq : r.latest x = g x := by
    apply le_antisymm _ (h.shared.bound x)
    rcases h.latest x with le | ⟨j, le⟩
    · exact le
    · refine le.trans_eq (overlay_clear _ _ ?_)
      intro w hw
      apply clear j w.entry
      rw [← fit.erased]
      exact List.mem_map_of_mem hw
  refine ⟨eq, ?_⟩
  simp only [finalMem, atView, eq]
  exact congrFun h.shared.data x

omit [DecidableEq T] in
public theorem Proofs.change_view (h : Match k m b r g) (hist : r'.history = r.history)
    (lt : r'.latest = r.latest) (barrier : r'.fenceView = r.fenceView)
    (bound : ∀ t, r'.view t ≤ join (r.view t) g) : Match k m b r' g := by
  refine h.move hist lt ?_ (barrier ▸ h.barrier)
  exact fun t x => (bound t x).trans (max_le (h.thread t x) (le_overlay g (b t) x))

omit [DecidableEq T] in
public theorem Proofs.next_free (h : Match k m b r g) (valid : Valid (k + 1) b) :
    r.history (k + 1) = none := by
  by_contra live
  obtain ⟨t, w, hw, eq⟩ := h.future _ live (Nat.lt_succ_self k)
  exact ((valid.ordered t).1 w hw).ne' eq

-- Immediate shared writes can carry a different view from the issuer's,
-- as in one-way acquire and release RMWs.
public theorem Proofs.install (h : Match k m b r g) (valid : Valid (k + 1) b)
    (t : T) (a : Nat) (bs : List Byte) (pub : View)
    (hist : r'.history = Function.update r.history (k + 1) (some ⟨entryByte a bs, pub⟩))
    (lt : r'.latest = advance r.latest a bs (k + 1)) (barrier : r'.fenceView = r.fenceView)
    (past : pub ≤ advance g a bs (k + 1)) (bound : r'.view t ≤ advance g a bs (k + 1))
    (frame : ∀ j, j ≠ t → r'.view j = r.view j) :
    Match (k + 1) (writeMem m a bs) b r' (advance g a bs (k + 1)) := by
  let w : Slot := ⟨k + 1, (a, bs)⟩
  have ext : Extends r r' := by
    refine ⟨?_, by rw [lt]; exact le_bump _ w⟩
    intro n live
    have ne : n ≠ k + 1 := fun eq => live (eq ▸ Proofs.next_free h valid)
    rw [hist, Function.update_of_ne ne]
  have issued : Issued r' g w := by
    refine ⟨?_, ?_, ?_⟩
    · simp [w, hist, released]
    · simpa [w, hist, released, bump] using past
    · intro x hx
      change InSpan a bs.length x at hx
      simp [w, lt, advance, ite_eq_left hx]
  have up := le_bump g w
  refine ⟨(h.shared.extend ext).push issued (fun x => (h.clock x).trans (Nat.le_succ k)),
    bump_bound h.clock w (Nat.le_succ k), fun t => (h.queue t).extend ext up, ?_,
    barrier ▸ h.barrier.trans up, ?_, ?_⟩
  · intro j
    by_cases eq : j = t
    · subst j
      exact bound.trans (le_overlay _ _)
    · rw [frame j eq]
      exact (h.thread j).trans (overlay_le up _)
  · intro n live later
    rw [hist, Function.update_of_ne later.ne'] at live
    exact h.future n live (by omega)
  · intro x
    by_cases eq : r'.latest x = r.latest x
    · rw [eq]
      rcases h.latest x with le | ⟨j, le⟩
      · exact .inl (le.trans (up x))
      · exact .inr ⟨j, le.trans (overlay_le up _ x)⟩
    · left
      rw [lt] at eq ⊢
      unfold advance at eq ⊢
      split at eq
      · rename_i hx
        rw [ite_eq_left hx, ite_eq_left hx]
        omega
      · exact (eq rfl).elim

end Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation
