module

public import Silmaril.Machine.BPF.Loops.Defs
import Silmaril.Proofs.Machine.BPF.Loops.Contracts

/-! # Correspondence, bounds and progress for BPF loops -/

public section

namespace Silmaril.Machine.BPF.Loops

variable {α κ ν μ σ Q : Type}

/-! ## Counted loops and helper callbacks -/

theorem counted_unroll (f : Body Nat σ) (n i seen : Nat) (s : σ) :
    counted f n i seen s = walk f (List.range' i n) seen s :=
  Proofs.Machine.BPF.Loops.counted_unroll f n i seen s

theorem walk_map (f : Body α σ) (g : κ → α) (xs : List κ) (seen : Nat) (s : σ) :
    walk f (xs.map g) seen s = walk (fun k => f (g k)) xs seen s :=
  Proofs.Machine.BPF.Loops.walk_map f g xs seen s

theorem walk_counts (f : Body α σ) (xs : List α) (seen : Nat) (s : σ) :
    let r := walk f xs seen s
    r.visits ≤ seen + xs.length ∧
      (r.control = .more → r.visits = seen + xs.length) ∧
      (r.control = .stop → seen < r.visits) :=
  Proofs.Machine.BPF.Loops.walk_counts f xs seen s

theorem walk_append (f : Body α σ) (xs ys : List α) (seen : Nat) (s : σ) :
    walk f (xs ++ ys) seen s =
      let r := walk f xs seen s
      if r.control = .stop then r else walk f ys r.visits r.state :=
  Proofs.Machine.BPF.Loops.walk_append f xs ys seen s

theorem walk_invariant (P : σ → Prop) (f : Body α σ) (xs : List α) (seen : Nat) (s : σ)
    (initial : P s) (step : ∀ x ∈ xs, ∀ t, P t → P (f x t).2) :
    P (walk f xs seen s).state :=
  Proofs.Machine.BPF.Loops.walk_invariant P f xs seen s initial step

theorem guarded_safe (step : σ → Option (Control × σ)) (P : σ → Prop)
    (preserves : ∀ s c t, P s → step s = some (c, t) → P t)
    (fuel seen : Nat) (s : σ) (initial : P s) (r : Run σ)
    (h : guarded step fuel seen s = some r) : P r.state :=
  Proofs.Machine.BPF.Loops.guarded_safe step P preserves fuel seen s initial r h

theorem guarded_total (step : σ → Option (Control × σ)) (rank : σ → Nat)
    (dec : ∀ s t, step s = some (.more, t) → rank t < rank s)
    (fuel seen : Nat) (s : σ) (enough : rank s < fuel) :
    ∃ r, guarded step fuel seen s = some r ∧ r.visits ≤ seen + rank s + 1 :=
  Proofs.Machine.BPF.Loops.guarded_total step rank dec fuel seen s enough

theorem bpfLoop_flags (n : UInt32) (flags : UInt64) (f : Body UInt64 σ) (s : σ)
    (h : flags ≠ 0) : bpfLoop n flags f s = ⟨-22, s⟩ := by
  simp [bpfLoop, h]

theorem bpfLoop_tooBig (n : UInt32) (f : Body UInt64 σ) (s : σ)
    (h : maxLoops < n.toNat) : bpfLoop n 0 f s = ⟨-7, s⟩ := by
  simp [bpfLoop, h]

theorem bpfLoop_unroll (n : UInt32) (f : Body UInt64 σ) (s : σ) (h : n.toNat ≤ maxLoops) :
    bpfLoop n 0 f s = (walk f ((List.range n.toNat).map UInt64.ofNat) 0 s).reply := by
  simp [bpfLoop, Nat.not_lt.mpr h, bounded, counted_unroll, walk_map, List.range_eq_range']

theorem mapElem_flags (map : μ) (entries : List (κ × ν)) (flags : UInt64)
    (f : μ → κ → ν → σ → Control × σ) (s : σ) (h : flags ≠ 0) :
    bpfForEachMapElem map entries flags f s = ⟨-22, s⟩ := by
  simp [bpfForEachMapElem, h]

theorem bpfLoop_bound (n : UInt32) (f : Body UInt64 σ) (s : σ) (h : n.toNat ≤ maxLoops) :
    let r := bpfLoop n 0 f s
    0 ≤ r.rc ∧ r.rc ≤ n.toNat ∧ r.rc ≤ maxLoops :=
  Proofs.Machine.BPF.Loops.bpfLoop_bound n f s h

theorem mapElem_bound (map : μ) (entries : List (κ × ν))
    (f : μ → κ → ν → σ → Control × σ) (s : σ) :
    let r := bpfForEachMapElem map entries 0 f s
    0 ≤ r.rc ∧ r.rc ≤ entries.length :=
  Proofs.Machine.BPF.Loops.mapElem_bound map entries f s

/-! ## Slot lifecycle, safety and progress -/

theorem slot_drained (pull : Next Q α) :
    Slot.drained.next pull = some (none, .drained) := rfl

theorem slot_destroy_once (slot : Slot Q) :
    slot.destroy.bind Slot.destroy = none := by
  cases slot <;> rfl

theorem drive_safe (pull : Next Q α) (f : Body α σ) (P : σ → Prop)
    (step : ∀ x t, P t → P (f x t).2)
    (fuel seen : Nat) (slot : Slot Q) (s : σ) (initial : P s)
    (r : Run σ) (last : Slot Q) (h : drive pull f fuel seen slot s = some (r, last)) :
    P r.state ∧ last = .free :=
  Proofs.Machine.BPF.Loops.drive_safe pull f P step fuel seen slot s initial r last h

theorem drive_total (pull : Next Q α) (rank : Q → Nat) (dec : Decreases pull rank)
    (f : Body α σ) (fuel seen : Nat) (q : Q) (s : σ) (enough : rank q < fuel) :
    ∃ r, drive pull f fuel seen (.active q) s = some (r, .free) :=
  Proofs.Machine.BPF.Loops.drive_total pull rank dec f fuel seen q s enough

theorem no_progress (fuel seen : Nat) (s : σ) :
    drive (fun q : Unit => some ((), q)) (fun _ t => (.more, t))
      fuel seen (.active ()) s = none :=
  Proofs.Machine.BPF.Loops.no_progress fuel seen s

theorem cursor_size (q : Cursor α) : q.view.length = q.size :=
  Proofs.Machine.BPF.Loops.cursor_size q

theorem cursor_step (q : Cursor α) :
    match q.pull with
    | none => q.view = []
    | some (x, rest) => q.view = x :: rest.view :=
  Proofs.Machine.BPF.Loops.cursor_step q

theorem cursor_decreases : Decreases (Cursor.pull (α := α)) Cursor.size :=
  Proofs.Machine.BPF.Loops.cursor_decreases

theorem drive_view (f : Body α σ) (fuel seen : Nat) (q : Cursor α) (s : σ)
    (enough : q.size < fuel) :
    drive Cursor.pull f fuel seen (.active q) s = some (walk f q.view seen s, .free) :=
  Proofs.Machine.BPF.Loops.drive_view f fuel seen q s enough

theorem forEach_view (it : Created α) (f : Body α σ) (s : σ) :
    bpfForEach it f s = walk f it.cursor.view 0 s :=
  Proofs.Machine.BPF.Loops.forEach_view it f s

theorem forEach_scope (it : Created α) (f : Body α σ) (s : σ) :
    (Slot.free.new it.cursor).bind (fun slot =>
      drive Cursor.pull f (it.cursor.size + 1) 0 slot s) =
        some (bpfForEach it f s, .free) :=
  Proofs.Machine.BPF.Loops.forEach_scope it f s

/-! ## Numeric, bit and task iterators -/

theorem num_contract (lo hi : Int32) :
    let it := numNew lo hi
    it.cursor.size ≤ maxLoops ∧
      (it.rc = 0 ↔ lo.toInt ≤ hi.toInt ∧ hi.toInt - lo.toInt ≤ maxLoops) ∧
      (it.rc ≠ 0 → it.cursor.pull = none) :=
  Proofs.Machine.BPF.Loops.num_contract lo hi

theorem num_mem (lo hi : Int32) (x : Int) :
    x ∈ (numNew lo hi).cursor.view ↔
      (numNew lo hi).rc = 0 ∧ lo.toInt ≤ x ∧ x < hi.toInt :=
  Proofs.Machine.BPF.Loops.num_mem lo hi x

theorem num_scope (lo hi : Int32) (f : Body Int σ) (s : σ) :
    drive numPull f ((numNew lo hi).cursor.size + 1) 0 (.active (numInit lo hi)) s =
      some (bpfFor lo hi f s, .free) :=
  Proofs.Machine.BPF.Loops.num_scope lo hi f s

theorem bitPositions_mem (words : Array UInt64) (i : Nat) :
    i ∈ bitPositions words ↔
      i < 64 * words.size ∧ (words.getD (i / 64) 0).toNat.testBit (i % 64) = true := by
  simp [bitPositions]

theorem bitPositions_order (words : Array UInt64) :
    (bitPositions words).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem bits_bound (words : Array UInt64) :
    (bitsNew words).cursor.size ≤ 64 * 511 :=
  Proofs.Machine.BPF.Loops.bits_bound words

theorem task_failure (init : TaskChain α) (others : List (TaskChain α))
    (target : Option (TaskChain α)) (flags : UInt32)
    (h : (taskNew init others target flags).rc ≠ 0) :
    taskNew init others target flags = .empty (-22) :=
  Proofs.Machine.BPF.Loops.task_failure init others target flags h

/-! ## Iterator programs -/

theorem tick_finished (p : Program α σ) (q : Session α) (s : σ) (h : q.finished = true) :
    tick p q s = ⟨q, 0, [], s⟩ := by
  simp [tick, h]

theorem tick_progress (p : Program α σ) (q : Session α) (s : σ)
    (live : q.finished = false) :
    let t := tick p q s
    t.session.id = q.id ∧
      ((t.rc = 0 ∧ t.session.remaining + 1 = q.remaining) ∨
       (t.rc = -11 ∧ t.session = q ∧ t.output = [])) :=
  Proofs.Machine.BPF.Loops.tick_progress p q s live

theorem attempts_finish (p : Program α σ)
    (accept : ∀ id seq x t, (p id seq (some x) t).1 = .accept)
    (k : Nat) (q : Session α) (s : σ) (enough : q.remaining ≤ k) :
    (attempts p k q s).1.finished = true :=
  Proofs.Machine.BPF.Loops.attempts_finish p accept k q s enough

theorem attempts_retry (k : Nat) (id : UInt64) (x : α) (s : σ) :
    attempts (fun _ _ _ t => (.retry, [], t)) k (Session.start id [x]) s =
      (Session.start id [x], s) :=
  Proofs.Machine.BPF.Loops.attempts_retry k id x s

end Silmaril.Machine.BPF.Loops
