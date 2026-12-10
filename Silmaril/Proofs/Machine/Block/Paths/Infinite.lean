module

public import Silmaril.Machine.Block.Paths.Defs
import Silmaril.Proofs.Machine.Block.Paths.Composition

/-! # Grouping and expanding infinite internal paths -/

public section
namespace Silmaril.Machine.Block.Paths.Proofs

variable {S A L I E T B : Type} {s t : S} {es : List E}
variable {here : S → L} {U : L → Prop} {op : Op S E T} {x : Execution S E}

theorem diverges_iff :
    Semantics.Region.Diverges (system here op) (inside U) (.ok s) ↔
      ∃ x, Execution.Within here U op s x := by
  constructor
  · rintro ⟨states, events, init, h⟩
    have normal (n) : ∃ t, states n = .ok t := by
      have hin := (h n).1
      cases eq : states n with
      | error k => rw [eq] at hin; contradiction
      | ok t => exact ⟨t, rfl⟩
    choose state eq using normal
    simp only [eq] at init h
    exact ⟨⟨state, events⟩, Except.ok.inj init, fun n => (h n).1, fun n => (h n).2⟩
  · rintro ⟨x, init, hin, step⟩
    exact ⟨fun n => .ok (x.state n), x.events, congrArg Except.ok init,
      fun n => ⟨hin n, step n⟩⟩

private theorem log_add (x : Execution S E) (i k l : Nat) :
    x.log i (k + l) = x.log i k ++ x.log (i + k) l := by
  induction k generalizing i with
  | zero => simp [Execution.log]
  | succ k ih =>
    rw [Nat.succ_add, Execution.log, ih, Execution.log, List.append_assoc]
    rw [show i + 1 + k = i + (k + 1) by omega]

private theorem log_mono {i j : Nat} (h : i ≤ j) : x.log 0 i <+: x.log 0 j := by
  rw [show j = i + (j - i) by omega, log_add]
  exact ⟨_, rfl⟩

private theorem log_congr {a b : Execution S E} {i j k : Nat}
    (h : ∀ n < k, a.events (i + n) = b.events (j + n)) : a.log i k = b.log j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [log_add, log_add, ih (fun n hn => h n (by omega))]
    simp only [Execution.log, h k (by omega)]

theorem silent_iff :
    x.SilentAfter es ↔ x.prefixes es ∧ ∀ ys, x.prefixes ys → ys <+: es := by
  constructor
  · rintro ⟨n, rfl, silent⟩
    have eq (k : Nat) : x.log 0 (n + k) = x.log 0 n := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc, log_add, ih]
        simp [Execution.log, silent (n + k) (by omega)]
    refine ⟨⟨n, List.prefix_rfl⟩, ?_⟩
    rintro ys ⟨j, hj⟩
    rw [← eq j]
    exact hj.trans (log_mono (by omega))
  · rintro ⟨⟨n, hn⟩, greatest⟩
    have eq (m) (hm : n ≤ m) : x.log 0 m = es :=
      (greatest _ ⟨m, List.prefix_rfl⟩).eq_of_length_le (hn.trans (log_mono hm)).length_le
    refine ⟨n, eq n (by omega), fun m hm => ?_⟩
    have e := eq (m + 1) (by omega)
    rw [log_add, eq m hm] at e
    simpa [Execution.log] using e

theorem visible_iff : x.InfinitelyVisible ↔ ¬ ∃ es, x.SilentAfter es := by
  simp [Execution.InfinitelyVisible, Execution.SilentAfter]

theorem visible_unbounded :
    x.InfinitelyVisible ↔ ∀ k : Nat, ∃ n, k ≤ (x.log 0 n).length := by
  constructor
  · intro h k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, emit⟩ := h n
      have le := (log_mono (x := x) hm).length_le
      have pos := List.length_pos_of_ne_nil emit
      refine ⟨m + 1, ?_⟩
      rw [log_add]
      simp only [Nat.zero_add, Execution.log, List.append_nil, List.length_append]
      omega
  · intro h
    apply visible_iff.mpr
    rintro ⟨es, he⟩
    obtain ⟨n, hn⟩ := h (es.length + 1)
    have le := ((silent_iff.mp he).2 _ ⟨n, List.prefix_rfl⟩).length_le
    omega

variable {M : ISA S A L I E T} {src : B → Source L I} {g : Region S L B}
variable {b pc : Execution S E} {cut : Nat → Nat}

theorem cut_strict (h : M.Groups src g b pc cut) : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [h.next]
  simp [Source.code]

theorem cut_log (h : M.Groups src g b pc cut) (n : Nat) :
    pc.log 0 (cut n) = b.log 0 n := by
  induction n with
  | zero => rw [h.zero]; rfl
  | succ n ih =>
    rw [h.next, log_add, Nat.zero_add, h.events, ih, log_add]
    simp [Execution.log]

theorem cut_prefixes (h : M.Groups src g b pc cut) : b.prefixes = pc.prefixes := by
  funext es
  apply propext
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨cut n, by rw [cut_log h]; exact hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← cut_log h]
    exact hn.trans (log_mono ((cut_strict h).id_le n))

private theorem dispatch_log (h : Execution.Within M.here g.support M.dispatch s pc)
    (i k : Nat) : M.steps k (pc.state i) (pc.log i k) (.ok (pc.state (i + k))) := by
  induction k generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [show i + (k + 1) = i + 1 + k by omega]
    exact .inl ⟨_, _, _, h.step i, ih (i + 1), rfl⟩

/-- Sample a given dispatch execution. The next length is determined by the
route at the current cut, without a bound on block size. -/
theorem contract_infinite (w : M.Closed src g) (hs : g.admit s)
    (h : Execution.Within M.here g.support M.dispatch s pc) :
    ∃ b cut, Execution.Within M.here g.support (M.routed src g) s b ∧
      M.Groups src g b pc cut := by
  let len i := (src (g.route (M.here (pc.state i)))).code.length
  let cut : Nat → Nat := Nat.rec 0 (fun _ i => i + len i)
  let b : Execution S E := ⟨fun n => pc.state (cut n), fun n => pc.log (cut n) (len (cut n))⟩
  have step (n) (ha : g.admit (b.state n)) :
      M.routed src g (b.state n) (b.events n) (.ok (b.state (n + 1))) := by
    obtain ⟨_, valid⟩ := w _ ha
    unfold ISA.routed ISA.blocks
    rw [prefix_simulation (suffix := []) (by simpa using valid)]
    exact dispatch_log h (cut n) (len (cut n))
  have admitted (n) : g.admit (b.state n) := by
    induction n with
    | zero => change g.admit (pc.state 0); rwa [h.start]
    | succ n ih => exact sequence_post (w _ ih).2 (step n ih) (h.internal _)
  exact ⟨b, cut, ⟨h.start, fun n => h.internal (cut n), fun n => step n (admitted n)⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Open a normal source path into indexed states and event lists.
Only indices below the length carry edges. The endpoint is at the length. -/
private theorem open_path {code : List (Occurrence L I)} {post : S → Prop}
    (valid : M.Valid post code s) (sub : ∀ o ∈ code, U o.label)
    (run : sequence M.occurrence code s es (.ok t)) :
    ∃ x : Execution S E, x.state 0 = s ∧ x.state code.length = t ∧ x.log 0 code.length = es ∧
      ∀ i < code.length, U (M.here (x.state i)) ∧
        M.dispatch (x.state i) (x.events i) (.ok (x.state (i + 1))) := by
  induction code generalizing s es with
  | nil =>
    obtain ⟨rfl, eq⟩ := run
    exact ⟨⟨fun _ => s, fun _ => []⟩, rfl, (Except.ok.inj eq).symm, rfl, by simp⟩
  | cons o rest ih =>
    rcases run with ⟨u, xs, ys, hp, hq, rfl⟩ | ⟨_, _, bad⟩
    · obtain ⟨a, init, last, log, edges⟩ := ih (valid.2.2.2 xs u hp.2).2
        (fun j hj => sub j (.tail _ hj)) hq
      let x : Execution S E := ⟨(Nat.casesOn · s a.state), (Nat.casesOn · xs a.events)⟩
      refine ⟨x, rfl, last, ?_, ?_⟩
      · change xs ++ x.log 1 rest.length = _
        rw [← log]
        congr 1
        apply log_congr
        intro n _
        rw [Nat.one_add, Nat.zero_add]
      · intro i hi
        cases i with
        | zero =>
          change U (M.here s) ∧ M.dispatch s xs (.ok (a.state 0))
          rw [init, ← occurrence_eq valid]
          exact ⟨valid.1.symm ▸ sub o (.head _), hp⟩
        | succ i => exact edges i (by simpa using hi)
    · cases bad

/-- The half-open intervals between successive cuts cover every instruction
index exactly once, even when the corresponding logs are empty. -/
private theorem partition (zero : cut 0 = 0) (mono : StrictMono cut) :
    ∃ owner : Nat → Nat,
      (∀ i, cut (owner i) ≤ i ∧ i < cut (owner i + 1)) ∧
      (∀ n i, cut n ≤ i → i < cut (n + 1) → owner i = n) := by
  have cover (i : Nat) : ∃ n, cut n ≤ i ∧ i < cut (n + 1) := by
    induction i with
    | zero => exact ⟨0, zero.le, zero.ge.trans_lt (mono (Nat.lt_succ_self 0))⟩
    | succ i ih =>
      obtain ⟨n, lo, hi⟩ := ih
      by_cases h : i + 1 < cut (n + 1)
      · exact ⟨n, by omega, h⟩
      · have more : cut (n + 1) < cut (n + 1 + 1) := mono (Nat.lt_succ_self (n + 1))
        exact ⟨n + 1, by omega, by omega⟩
  choose owner bounds using cover
  refine ⟨owner, bounds, ?_⟩
  intro n i lo hi
  obtain ⟨left, right⟩ := bounds i
  have := mono.lt_iff_lt.mp (lt_of_le_of_lt left hi)
  have := mono.lt_iff_lt.mp (lt_of_le_of_lt lo right)
  omega

/-- Select a finite witness for each block of the given run and join at the
shared full state. No choice of a new block successor is needed. -/
theorem expand_infinite (w : M.Closed src g) (hs : g.admit s)
    (h : Execution.Within M.here g.support (M.routed src g) s b) :
    ∃ pc cut, Execution.Within M.here g.support M.dispatch s pc ∧
      M.Groups src g b pc cut := by
  have admitted (n) : g.admit (b.state n) := by
    induction n with
    | zero => rwa [h.start]
    | succ n ih => exact sequence_post (w _ ih).2 (h.step n) (h.internal _)
  let len n := (src (g.route (M.here (b.state n)))).code.length
  have pos (n) : 0 < len n := by simp [len, Source.code]
  have pieces (n) : ∃ x : Execution S E, x.state 0 = b.state n ∧
      x.state (len n) = b.state (n + 1) ∧ x.log 0 (len n) = b.events n ∧
      ∀ i < len n, g.support (M.here (x.state i)) ∧
        M.dispatch (x.state i) (x.events i) (.ok (x.state (i + 1))) :=
    open_path (w _ (admitted n)).2 (w _ (admitted n)).1 (h.step n)
  choose piece init last log edges using pieces
  let cut : Nat → Nat := Nat.rec 0 (fun n i => i + len n)
  have next (n) : cut (n + 1) = cut n + len n := rfl
  have mono : StrictMono cut :=
    strictMono_nat_of_lt_succ fun n => by rw [next]; exact Nat.lt_add_of_pos_right (pos n)
  obtain ⟨owner, bounds, unique⟩ := partition (cut := cut) rfl mono
  let pc : Execution S E :=
    ⟨fun i => (piece (owner i)).state (i - cut (owner i)),
     fun i => (piece (owner i)).events (i - cut (owner i))⟩
  have localEq (n i) (hi : i < len n) :
      pc.state (cut n + i) = (piece n).state i ∧
      pc.events (cut n + i) = (piece n).events i := by
    have own := unique n (cut n + i) (by omega) (by rw [next]; omega)
    simp [pc, own]
  have entry (n) : pc.state (cut n) = b.state n :=
    (localEq n 0 (pos n)).1.trans (init n)
  have stateEq (n i) (hi : i ≤ len n) : pc.state (cut n + i) = (piece n).state i := by
    rcases hi.lt_or_eq with lt | rfl
    · exact (localEq n i lt).1
    · exact (entry (n + 1)).trans (last n).symm
  have run (j) : g.support (M.here (pc.state j)) ∧
      M.dispatch (pc.state j) (pc.events j) (.ok (pc.state (j + 1))) := by
    obtain ⟨lo, hi⟩ := bounds j
    rw [next] at hi
    generalize owner j = n at lo hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le lo
    have lt : i < len n := by omega
    rw [(localEq n i lt).1, (localEq n i lt).2, Nat.add_assoc, stateEq n (i + 1) (by omega)]
    exact edges n i lt
  refine ⟨pc, cut, ⟨(entry 0).trans h.start, fun i => (run i).1, fun i => (run i).2⟩,
    rfl, next, entry, fun n => ?_⟩
  rw [← log n]
  exact log_congr fun i hi => by rw [Nat.zero_add]; exact (localEq n i hi).2

theorem infinite_iff (w : M.Closed src g) (hs : g.admit s) (word : List E → Prop) :
    (∃ b, Execution.Within M.here g.support (M.routed src g) s b ∧ b.prefixes = word) ↔
    (∃ pc, Execution.Within M.here g.support M.dispatch s pc ∧ pc.prefixes = word) := by
  constructor
  · rintro ⟨b, h, eq⟩
    obtain ⟨pc, _, run, groups⟩ := expand_infinite w hs h
    exact ⟨pc, run, (cut_prefixes groups).symm.trans eq⟩
  · rintro ⟨pc, h, eq⟩
    obtain ⟨b, _, run, groups⟩ := contract_infinite w hs h
    exact ⟨b, run, (cut_prefixes groups).trans eq⟩

theorem region_diverges_iff (w : M.Closed src g) (hs : g.admit s) :
    Semantics.Region.Diverges (system M.here (M.routed src g)) (inside g.support) (.ok s) ↔
      Semantics.Region.Diverges (system M.here M.dispatch) (inside g.support) (.ok s) := by
  rw [diverges_iff, diverges_iff]
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨pc, _, run, _⟩ := expand_infinite w hs h
    exact ⟨pc, run⟩
  · rintro ⟨pc, h⟩
    obtain ⟨b, _, run, _⟩ := contract_infinite w hs h
    exact ⟨b, run⟩

theorem wired_no_infinite (w : M.Wired src g) (hs : g.admit s) :
    ¬ Semantics.Region.Diverges (system M.here M.dispatch) (inside g.support) (.ok s) := by
  rw [← region_diverges_iff (wired_closed w) hs, diverges_iff]
  rintro ⟨b, h⟩
  let rank n := g.rank (M.here (b.state n))
  have bound (n) : g.admit (b.state n) ∧ rank n + n ≤ rank 0 := by
    induction n with
    | zero => exact ⟨by rwa [h.start], le_rfl⟩
    | succ n ih =>
      obtain ⟨ha, lt⟩ := sequence_post (w _ ih.1).2 (h.step n) (h.internal _)
      change rank (n + 1) < rank n at lt
      exact ⟨ha, by omega⟩
  have := (bound (rank 0 + 1)).2
  omega

theorem regions_cases {R : Type} {rs : R → Region S L B} {id : R}
    (w : M.Closed src (rs id)) (hs : (rs id).admit s) :
    (∃ es y, M.regions src rs id s es y) ∨
    (∃ es t, M.regionsBlocked src rs id s es t) ∨
    (∃ word, M.regionsInfinite src rs id s word) := by
  by_cases exit : ∃ es y, M.regions src rs id s es y
  · exact .inl exit
  by_cases blocked : ∃ es t, M.regionsBlocked src rs id s es t
  · exact .inr (.inl blocked)
  have hin := admitted_inside w hs
  obtain ⟨pc, run⟩ := infinite_of_progress M.dispatch M.here (rs id).support hin
    (fun es y h => exit ⟨es, y, hs, (closed_composition w hs).symm ▸ h⟩)
    (fun es t h stuck => blocked ⟨es, t, hs, (blocked_iff w hs).mpr ⟨h, stuck⟩⟩)
  exact .inr (.inr ⟨pc.prefixes, hs, (infinite_iff w hs _).mpr ⟨pc, run, rfl⟩⟩)

end Silmaril.Machine.Block.Paths.Proofs
