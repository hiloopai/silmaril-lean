module

public import Silmaril.Machine.BPF.Loops.Defs

/-! Proofs for the Linux callback and iterator contracts. -/

public section

namespace Silmaril.Proofs.Machine.BPF.Loops

open Silmaril.Machine.BPF.Loops

variable {α κ ν μ σ Q : Type}

theorem counted_unroll (f : Body Nat σ) (n i seen : Nat) (s : σ) :
    counted f n i seen s = walk f (List.range' i n) seen s := by
  induction n generalizing i seen s with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, walk, counted]
    obtain ⟨c, t⟩ := f i s
    cases c <;> simp [ih]

theorem walk_map (f : Body α σ) (g : κ → α) (xs : List κ) (seen : Nat) (s : σ) :
    walk f (xs.map g) seen s = walk (fun k => f (g k)) xs seen s := by
  induction xs generalizing seen s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, walk]
    obtain ⟨c, t⟩ := f (g x) s
    cases c <;> simp [ih]

theorem walk_counts (f : Body α σ) (xs : List α) (seen : Nat) (s : σ) :
    let r := walk f xs seen s
    r.visits ≤ seen + xs.length ∧
      (r.control = .more → r.visits = seen + xs.length) ∧
      (r.control = .stop → seen < r.visits) := by
  induction xs generalizing seen s with
  | nil => simp [walk]
  | cons x xs ih =>
    rw [walk]
    obtain ⟨c, t⟩ := f x s
    cases c with
    | stop => simp
    | more =>
      obtain ⟨hb, hm, hs⟩ := ih (seen + 1) t
      simp only [List.length_cons]
      refine ⟨by omega, fun h => ?_, fun h => ?_⟩
      · specialize hm h
        omega
      · specialize hs h
        omega

theorem walk_append (f : Body α σ) (xs ys : List α) (seen : Nat) (s : σ) :
    walk f (xs ++ ys) seen s =
      let r := walk f xs seen s
      if r.control = .stop then r else walk f ys r.visits r.state := by
  induction xs generalizing seen s with
  | nil => simp [walk]
  | cons x xs ih =>
    simp only [List.cons_append, walk]
    obtain ⟨c, t, h⟩ : ∃ c t, f x s = (c, t) := ⟨_, _, rfl⟩
    cases c <;> simp [h, ih]

theorem walk_invariant (P : σ → Prop) (f : Body α σ) (xs : List α) (seen : Nat) (s : σ)
    (initial : P s) (step : ∀ x ∈ xs, ∀ t, P t → P (f x t).2) :
    P (walk f xs seen s).state := by
  induction xs generalizing seen s with
  | nil => exact initial
  | cons x xs ih =>
    have ht := step x (by simp) s initial
    rw [walk]
    generalize f x s = p at ht ⊢
    obtain ⟨c, t⟩ := p
    cases c with
    | stop => exact ht
    | more => exact ih _ _ ht (fun y hy => step y (by simp [hy]))

theorem guarded_safe (step : σ → Option (Control × σ)) (P : σ → Prop)
    (preserves : ∀ s c t, P s → step s = some (c, t) → P t)
    (fuel seen : Nat) (s : σ) (initial : P s) (r : Run σ)
    (h : guarded step fuel seen s = some r) : P r.state := by
  induction fuel generalizing seen s with
  | zero => simp [guarded] at h
  | succ fuel ih =>
    rw [guarded] at h
    cases hs : step s with
    | none =>
      simp [hs] at h
      subst r
      exact initial
    | some v =>
      obtain ⟨c, t⟩ := v
      have ht := preserves s c t initial hs
      cases c <;> simp [hs] at h
      · exact ih _ _ ht h
      · subst r
        exact ht

theorem guarded_total (step : σ → Option (Control × σ)) (rank : σ → Nat)
    (dec : ∀ s t, step s = some (.more, t) → rank t < rank s)
    (fuel seen : Nat) (s : σ) (enough : rank s < fuel) :
    ∃ r, guarded step fuel seen s = some r ∧ r.visits ≤ seen + rank s + 1 := by
  induction fuel generalizing seen s with
  | zero => omega
  | succ fuel ih =>
    rw [guarded]
    cases h : step s with
    | none => exact ⟨_, rfl, by dsimp; omega⟩
    | some v =>
      obtain ⟨c, t⟩ := v
      cases c with
      | stop => exact ⟨_, rfl, by dsimp; omega⟩
      | more =>
        have hd := dec s t h
        obtain ⟨r, hr, hb⟩ := ih (seen + 1) t (by omega)
        exact ⟨r, hr, by omega⟩

theorem bpfLoop_bound (n : UInt32) (f : Body UInt64 σ) (s : σ) (h : n.toNat ≤ maxLoops) :
    let r := bpfLoop n 0 f s
    0 ≤ r.rc ∧ r.rc ≤ n.toNat ∧ r.rc ≤ maxLoops := by
  have hb := (walk_counts (fun i => f (UInt64.ofNat i)) (List.range' 0 n.toNat) 0 s).1
  simp only [List.length_range', Nat.zero_add] at hb
  simp only [bpfLoop, ne_eq, not_true_eq_false, ↓reduceIte, Nat.not_lt.mpr h,
    bounded, counted_unroll, Run.reply]
  omega

theorem mapElem_bound (map : μ) (entries : List (κ × ν))
    (f : μ → κ → ν → σ → Control × σ) (s : σ) :
    let r := bpfForEachMapElem map entries 0 f s
    0 ≤ r.rc ∧ r.rc ≤ entries.length := by
  have hb := (walk_counts (fun kv => f map kv.1 kv.2) entries 0 s).1
  simp only [bpfForEachMapElem, ne_eq, not_true_eq_false, ↓reduceIte, Run.reply]
  omega

theorem drive_safe (pull : Next Q α) (f : Body α σ) (P : σ → Prop)
    (step : ∀ x t, P t → P (f x t).2)
    (fuel seen : Nat) (slot : Slot Q) (s : σ) (initial : P s)
    (r : Run σ) (last : Slot Q) (h : drive pull f fuel seen slot s = some (r, last)) :
    P r.state ∧ last = .free := by
  induction fuel generalizing seen slot s with
  | zero => simp [drive] at h
  | succ fuel ih =>
    cases slot with
    | free => simp [drive, Slot.next] at h
    | drained =>
      simp [drive, Slot.next, Slot.destroy] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨initial, rfl⟩
    | active q =>
      cases hp : pull q with
      | none =>
        simp [drive, Slot.next, Slot.destroy, hp] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨initial, rfl⟩
      | some pair =>
        obtain ⟨x, q'⟩ := pair
        have ht := step x s initial
        obtain ⟨c, t, hf⟩ : ∃ c t, f x s = (c, t) := ⟨_, _, rfl⟩
        rw [hf] at ht
        cases c with
        | stop =>
          simp [drive, Slot.next, Slot.destroy, hp, hf] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨ht, rfl⟩
        | more =>
          simp only [drive, Slot.next, hp, hf] at h
          exact ih _ _ _ ht h

theorem drive_total (pull : Next Q α) (rank : Q → Nat) (dec : Decreases pull rank)
    (f : Body α σ) (fuel seen : Nat) (q : Q) (s : σ) (enough : rank q < fuel) :
    ∃ r, drive pull f fuel seen (.active q) s = some (r, .free) := by
  induction fuel generalizing seen q s with
  | zero => omega
  | succ fuel ih =>
    cases hp : pull q with
    | none => simp [drive, Slot.next, Slot.destroy, hp]
    | some pair =>
      obtain ⟨x, q'⟩ := pair
      have hd := dec q x q' hp
      simp only [drive, Slot.next, hp]
      obtain ⟨c, t⟩ := f x s
      cases c with
      | stop => simp [Slot.destroy]
      | more => exact ih (seen + 1) q' t (by omega)

theorem no_progress (fuel seen : Nat) (s : σ) :
    drive (fun q : Unit => some ((), q)) (fun _ t => (.more, t))
      fuel seen (.active ()) s = none := by
  induction fuel generalizing seen with
  | zero => rfl
  | succ n ih => exact ih (seen + 1)

theorem cursor_size (q : Cursor α) : q.view.length = q.size := by
  cases q <;> simp [Cursor.view, Cursor.size]

theorem cursor_step (q : Cursor α) :
    match q.pull with
    | none => q.view = []
    | some (x, rest) => q.view = x :: rest.view := by
  cases q with
  | items xs => cases xs <;> rfl
  | span g i n =>
    cases n <;> simp [Cursor.pull, Cursor.view, List.range'_succ]

theorem cursor_decreases : Decreases (Cursor.pull (α := α)) Cursor.size := by
  intro q x q' hp
  have hv := cursor_step q
  rw [hp] at hv
  rw [← cursor_size, ← cursor_size, hv]
  simp

theorem drive_view (f : Body α σ) (fuel seen : Nat) (q : Cursor α) (s : σ)
    (enough : q.size < fuel) :
    drive Cursor.pull f fuel seen (.active q) s = some (walk f q.view seen s, .free) := by
  induction fuel generalizing seen q s with
  | zero => omega
  | succ fuel ih =>
    have hv := cursor_step q
    cases hp : q.pull with
    | none =>
      simp only [hp] at hv
      simp [drive, Slot.next, Slot.destroy, hp, hv, walk]
    | some pair =>
      obtain ⟨x, q'⟩ := pair
      have hd := cursor_decreases q x q' hp
      simp only [hp] at hv
      simp only [drive, Slot.next, hp, hv, walk]
      obtain ⟨c, t⟩ := f x s
      cases c with
      | stop => rfl
      | more => exact ih (seen + 1) q' t (by omega)

theorem forEach_view (it : Created α) (f : Body α σ) (s : σ) :
    bpfForEach it f s = walk f it.cursor.view 0 s := by
  unfold bpfForEach
  cases it.cursor with
  | items xs => rfl
  | span g i n => simp [Cursor.view, counted_unroll, walk_map]

theorem forEach_scope (it : Created α) (f : Body α σ) (s : σ) :
    (Slot.free.new it.cursor).bind (fun slot =>
      drive Cursor.pull f (it.cursor.size + 1) 0 slot s) =
        some (bpfForEach it f s, .free) := by
  rw [forEach_view]
  exact drive_view f (it.cursor.size + 1) 0 it.cursor s (by omega)

theorem num_contract (lo hi : Int32) :
    let it := numNew lo hi
    it.cursor.size ≤ maxLoops ∧
      (it.rc = 0 ↔ lo.toInt ≤ hi.toInt ∧ hi.toInt - lo.toInt ≤ maxLoops) ∧
      (it.rc ≠ 0 → it.cursor.pull = none) := by
  unfold numNew
  dsimp only
  split
  · simp [Created.empty, Cursor.size, Cursor.pull]; omega
  split
  · simp [Created.empty, Cursor.size, Cursor.pull]; omega
  · simp [Cursor.size]; omega

theorem num_mem (lo hi : Int32) (x : Int) :
    x ∈ (numNew lo hi).cursor.view ↔
      (numNew lo hi).rc = 0 ∧ lo.toInt ≤ x ∧ x < hi.toInt := by
  unfold numNew
  dsimp only
  split
  · simp [Created.empty, Cursor.view]
  split
  · simp [Created.empty, Cursor.view]
  simp only [Cursor.view, ← List.range_eq_range', List.mem_map, List.mem_range, true_and]
  constructor
  · rintro ⟨i, h, rfl⟩
    omega
  · intro h
    exact ⟨(x - lo.toInt).toNat, by omega, by omega⟩

private theorem succ_toInt (x hi : Int32) (h : x.toInt < hi.toInt) :
    (x + 1).toInt = x.toInt + 1 := by
  rw [Int32.toInt_add, Int32.toInt_one]
  have hmin := Int32.le_toInt x
  have hmax := Int32.toInt_lt hi
  have eq := Int32.toInt_ofInt_of_le (n := x.toInt + 1) (by omega) (by omega)
  rw [Int32.toInt_ofInt] at eq
  exact eq

private theorem num_drive (lo hi cur : Int32) (f : Body Int σ)
    (n i seen : Nat) (s : σ)
    (first : (cur + 1).toInt = lo.toInt + i)
    (last : lo.toInt + i + n = hi.toInt) :
    drive numPull f (n + 1) seen (.active ⟨cur, hi⟩) s =
      some (counted (fun k => f (lo.toInt + k)) n i seen s, .free) := by
  induction n generalizing cur i seen s with
  | zero =>
    have h : (cur + 1).toInt ≥ hi.toInt := by omega
    simp only [drive, Slot.next, numPull, ite_eq_left h, Slot.destroy, Option.map_some, counted]
  | succ n ih =>
    have h : (cur + 1).toInt < hi.toInt := by omega
    have h' := succ_toInt (cur + 1) hi h
    rw [drive, counted]
    simp only [Slot.next, numPull, ite_eq_right (Int.not_le.mpr h)]
    rw [first]
    obtain ⟨c, t⟩ := f (lo.toInt + i) s
    cases c with
    | stop => rfl
    | more => exact ih (cur + 1) (i + 1) (seen + 1) t (by omega) (by omega)

theorem num_scope (lo hi : Int32) (f : Body Int σ) (s : σ) :
    drive numPull f ((numNew lo hi).cursor.size + 1) 0 (.active (numInit lo hi)) s =
      some (bpfFor lo hi f s, .free) := by
  unfold numInit bpfFor numNew
  dsimp only
  split
  · rfl
  split
  · rfl
  simp only [Cursor.size, ↓reduceIte, bpfForEach]
  apply num_drive
  · rw [Int32.sub_add_cancel]
    omega
  · omega

theorem bits_bound (words : Array UInt64) :
    (bitsNew words).cursor.size ≤ 64 * 511 := by
  unfold bitsNew
  split
  · simp [Created.empty, Cursor.size]
  split
  · simp [Created.empty, Cursor.size]
  change (bitPositions words).length ≤ _
  unfold bitPositions
  exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_range]; omega)

theorem task_failure (init : TaskChain α) (others : List (TaskChain α))
    (target : Option (TaskChain α)) (flags : UInt32)
    (h : (taskNew init others target flags).rc ≠ 0) :
    taskNew init others target flags = .empty (-22) := by
  unfold taskNew at h ⊢
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  cases target <;> simp_all

theorem tick_progress (p : Program α σ) (q : Session α) (s : σ)
    (live : q.finished = false) :
    let t := tick p q s
    t.session.id = q.id ∧
      ((t.rc = 0 ∧ t.session.remaining + 1 = q.remaining) ∨
       (t.rc = -11 ∧ t.session = q ∧ t.output = [])) := by
  simp only [tick, live, Bool.false_eq_true, ↓reduceIte]
  cases h : q.pending with
  | nil => simp [Session.remaining, live, h]
  | cons x xs =>
    cases hd : (p q.id q.seqNum (some x) s).1 <;>
      simp [Session.remaining, live, h, hd, Decision.showRc]

theorem attempts_finish (p : Program α σ)
    (accept : ∀ id seq x t, (p id seq (some x) t).1 = .accept)
    (k : Nat) (q : Session α) (s : σ) (enough : q.remaining ≤ k) :
    (attempts p k q s).1.finished = true := by
  induction k generalizing q s with
  | zero =>
    cases h : q.finished <;> simp [Session.remaining, attempts, h] at *
  | succ k ih =>
    rw [attempts]
    apply ih
    cases h : q.finished with
    | true => simp [tick, h, Session.remaining]
    | false =>
      obtain ⟨_, good | bad⟩ := tick_progress p q s h
      · omega
      · have ok : (tick p q s).rc = 0 := by
          simp only [tick, h, Bool.false_eq_true, ↓reduceIte]
          cases q.pending with
          | nil => rfl
          | cons x xs =>
            have hd := accept q.id q.seqNum x s
            generalize p q.id q.seqNum (some x) s = v at hd ⊢
            obtain ⟨d, bytes, t⟩ := v
            cases d <;> simp_all
        omega

theorem attempts_retry (k : Nat) (id : UInt64) (x : α) (s : σ) :
    attempts (fun _ _ _ t => (.retry, [], t)) k (Session.start id [x]) s =
      (Session.start id [x], s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

end Silmaril.Proofs.Machine.BPF.Loops
