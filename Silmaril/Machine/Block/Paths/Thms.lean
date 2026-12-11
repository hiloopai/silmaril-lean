module

public import Silmaril.Machine.Block.Paths.Defs
public import Silmaril.Machine.Trace
import Silmaril.Proofs.Machine.Block.Paths.Composition
import Silmaril.Proofs.Machine.Block.Paths.Infinite

/-! # Path comparison on admitted inputs -/

@[expose] public section
namespace Silmaril.Machine.Block.Paths

variable {S A L I E T B R K : Type} {s t : S} {es : List E} {y : Outcome S T}

theorem effects_append {X : Type} (observes : E → X → Prop) (xs ys : List E) (x : X) :
    effects observes (xs ++ ys) x ↔ effects observes xs x ∨ effects observes ys x := by
  simp only [effects, List.mem_append, or_and_right, exists_or]

@[simp] theorem idle_seq (p : Op S E T) : seq idle p = p := Proofs.idle_seq p

@[simp] theorem seq_idle (p : Op S E T) : seq p idle = p := Proofs.seq_idle p

theorem seq_assoc (p q r : Op S E T) : seq (seq p q) r = seq p (seq q r) :=
  Proofs.seq_assoc p q r

theorem seq_mono {p p' q q' : Op S E T} (hp : p ≤ p') (hq : q ≤ q') :
    seq p q ≤ seq p' q' := Proofs.seq_mono hp hq

/-- Resume at the actual intermediate state, or retain the terminal prefix unchanged. -/
theorem sequence_append (op : K → Op S E T) (xs ys : List K) :
    sequence op (xs ++ ys) = seq (sequence op xs) (sequence op ys) :=
  Proofs.sequence_append op xs ys

namespace ISA

variable {M : ISA S A L I E T} {post : S → Prop} {code : List (Occurrence L I)}

/-- Syntactic expansion, independent of image agreement. -/
theorem blocks_expand (M : ISA S A L I E T) (src : B → Source L I) (bs : List B) :
    sequence (M.blocks src) bs =
      sequence M.occurrence (compile (fun b => (src b).code) bs) :=
  Proofs.blocks_expand M src bs

/-- A source occurrence agrees with lookup at the actual PC, even for aliased labels. -/
theorem valid_decoded {o : Occurrence L I} (h : M.Valid post (o :: code) s) :
    M.decoded (M.pc s) = some o := by
  simp [decoded, h.2.1, show M.label (M.pc s) = o.label from h.1]

/-- A prefix can be observed even when no execution completes the suffix. -/
theorem prefix_simulation {suffix : List (Occurrence L I)}
    (h : M.Valid post (code ++ suffix) s) :
    sequence M.occurrence code s = M.steps code.length s :=
  Proofs.prefix_simulation h

/-- A source prefix has a dispatch run with the same log and tagged endpoint. -/
theorem prefix_runs {suffix : List (Occurrence L I)}
    (h : M.Valid post (code ++ suffix) s) (run : sequence M.occurrence code s es y) :
    Trace.Runs (system M.here M.dispatch).step (.ok s) es y :=
  Proofs.steps_runs (prefix_simulation h ▸ run)

/-- Both directions for the specified number of dispatches, short-circuiting terminals. -/
theorem sequence_simulation (h : M.Valid post code s) :
    sequence M.occurrence code s = M.steps code.length s :=
  prefix_simulation (suffix := []) (by simpa using h)

/-- Every normally reached intermediate state is certified for the remainder. -/
theorem valid_cut {suffix : List (Occurrence L I)} (h : M.Valid post (code ++ suffix) s)
    (run : sequence M.occurrence code s es (.ok t)) : M.Valid post suffix t :=
  Proofs.valid_cut h run

theorem sequence_post (h : M.Valid post code s)
    (run : sequence M.occurrence code s es (.ok t)) : post t :=
  Proofs.sequence_post h run

/-- A single path that stays inside until its final transfer covers the first boundary. -/
theorem block_first (U : L → Prop) {b : Source L I}
    (h : M.Valid (fun t => ¬ U (M.here t)) b.code s)
    (sub : ∀ o ∈ b.code, U o.label) :
    first M.here U M.dispatch s = sequence M.occurrence b.code s :=
  Proofs.block_first U h sub

variable {src : B → Source L I} {b : B} {g : Region S L B}

theorem block_simulation (h : M.Valid post (src b).code s) :
    M.blocks src b s = M.steps (src b).code.length s :=
  sequence_simulation h

/-- Forget descent while retaining the path checks and readmission. -/
theorem Wired.closed (w : M.Wired src g) : M.Closed src g := Proofs.wired_closed w

/-- Rank-free comparison, including all events of an early terminal. -/
theorem closed_composition (w : M.Closed src g) (hs : g.admit s) :
    first M.here g.support (M.routed src g) s = first M.here g.support M.dispatch s :=
  Proofs.closed_composition w hs

/-- A finite internal prefix can end partway through the next routed block. -/
theorem inside_iff (w : M.Closed src g) (hs : g.admit s) :
    Semantics.Region.Inside (system M.here M.dispatch) (inside g.support) (.ok s) es (.ok t) ↔
      ∃ o, M.AtCut src g s es t o :=
  Proofs.inside_iff w hs

theorem regionsBlocked_iff {rs : R → Region S L B} {id : R} (w : M.Closed src (rs id)) :
    M.regionsBlocked src rs id s es t ↔
      (rs id).admit s ∧
      Semantics.Region.Inside (system M.here M.dispatch) (inside (rs id).support)
        (.ok s) es (.ok t) ∧ Semantics.Region.Stuck (system M.here M.dispatch) (.ok t) :=
  and_congr_right fun h => Proofs.blocked_iff w h

theorem regions_closed_iff {rs : R → Region S L B} {id : R} (w : M.Closed src (rs id)) :
    M.regions src rs id s es y ↔
      (rs id).admit s ∧ first M.here (rs id).support M.dispatch s es y :=
  and_congr_right fun h => by rw [closed_composition w h]

theorem regions_closed_runs {rs : R → Region S L B} {id : R}
    (w : M.Closed src (rs id)) (run : M.regions src rs id s es y) :
    Trace.Runs (system M.here M.dispatch).step (.ok s) es y :=
  Proofs.firstExit_runs ((regions_closed_iff w).mp run).2

/-- Equality of finite first exits, including tagged terminal outcomes and all events. -/
theorem region_composition (w : M.Wired src g) (hs : g.admit s) :
    first M.here g.support (M.routed src g) s = first M.here g.support M.dispatch s :=
  closed_composition w.closed hs

theorem regions_iff {rs : R → Region S L B} {id : R} (w : M.Wired src (rs id)) :
    M.regions src rs id s es y ↔
      (rs id).admit s ∧ first M.here (rs id).support M.dispatch s es y :=
  regions_closed_iff w.closed

/-- Forget the boundary restriction to compose dispatch runs at a common state. -/
theorem regions_runs {rs : R → Region S L B} {id : R}
    (w : M.Wired src (rs id)) (run : M.regions src rs id s es y) :
    Trace.Runs (system M.here M.dispatch).step (.ok s) es y :=
  regions_closed_runs w.closed run

end ISA

namespace Execution

variable {here : S → L} {U : L → Prop} {op : Op S E T} {x : Execution S E}

/-- The existing regional divergence judgment, with its normal-state witness exposed. -/
theorem diverges_iff :
    Semantics.Region.Diverges (system here op) (inside U) (.ok s) ↔
      ∃ x, Within here U op s x :=
  Proofs.diverges_iff

theorem stuck_not_diverges (h : Semantics.Region.Stuck (system here op) (.ok s)) :
    ¬ Semantics.Region.Diverges (system here op) (inside U) (.ok s) := by
  rintro ⟨states, events, init, run⟩
  exact h.1 _ _ (init ▸ (run 0).2)

/-- A greatest observable prefix is the exact output before a silent tail. -/
theorem silent_iff :
    x.SilentAfter es ↔ x.prefixes es ∧ ∀ ys, x.prefixes ys → ys <+: es :=
  Proofs.silent_iff

/-- Exhaustive and disjoint for one execution. -/
theorem visible_iff : x.InfinitelyVisible ↔ ¬ ∃ es, x.SilentAfter es :=
  Proofs.visible_iff

theorem visible_unbounded :
    x.InfinitelyVisible ↔ ∀ k : Nat, ∃ n, k ≤ (x.log 0 n).length :=
  Proofs.visible_unbounded

end Execution

namespace ISA

variable {M : ISA S A L I E T} {src : B → Source L I} {g : Region S L B}
variable {b pc : Execution S E} {cut : Nat → Nat}

/-- Nonempty sources make the instruction cuts strictly increasing and cofinal. -/
theorem Groups.strictMono (h : M.Groups src g b pc cut) : StrictMono cut :=
  Proofs.cut_strict h

theorem Groups.log (h : M.Groups src g b pc cut) (n : Nat) :
    pc.log 0 (cut n) = b.log 0 n :=
  Proofs.cut_log h n

theorem Groups.prefixes (h : M.Groups src g b pc cut) : b.prefixes = pc.prefixes :=
  Proofs.cut_prefixes h

theorem Groups.silent_iff (h : M.Groups src g b pc cut) :
    b.SilentAfter es ↔ pc.SilentAfter es := by
  rw [Execution.silent_iff, Execution.silent_iff, h.prefixes]

theorem Groups.visible_iff (h : M.Groups src g b pc cut) :
    b.InfinitelyVisible ↔ pc.InfinitelyVisible := by
  simp only [Execution.visible_iff, h.silent_iff]

/-- Each infinite block run lifts to one coherent concrete dispatch run. -/
theorem expand_infinite (w : M.Closed src g) (hs : g.admit s)
    (h : Execution.Within M.here g.support (M.routed src g) s b) :
    ∃ pc cut, Execution.Within M.here g.support M.dispatch s pc ∧ M.Groups src g b pc cut :=
  Proofs.expand_infinite w hs h

/-- Any given infinite internal dispatch run partitions along its actual routes. -/
theorem contract_infinite (w : M.Closed src g) (hs : g.admit s)
    (h : Execution.Within M.here g.support M.dispatch s pc) :
    ∃ b cut, Execution.Within M.here g.support (M.routed src g) s b ∧ M.Groups src g b pc cut :=
  Proofs.contract_infinite w hs h

theorem region_diverges_iff (w : M.Closed src g) (hs : g.admit s) :
    Semantics.Region.Diverges (system M.here (M.routed src g)) (inside g.support) (.ok s) ↔
      Semantics.Region.Diverges (system M.here M.dispatch) (inside g.support) (.ok s) :=
  Proofs.region_diverges_iff w hs

theorem Wired.not_diverges (w : M.Wired src g) (hs : g.admit s) :
    ¬ Semantics.Region.Diverges (system M.here M.dispatch) (inside g.support) (.ok s) :=
  Proofs.wired_no_infinite w hs

theorem regionsInfinite_iff {rs : R → Region S L B} {id : R}
    (w : M.Closed src (rs id)) (word : List E → Prop) :
    M.regionsInfinite src rs id s word ↔ (rs id).admit s ∧
      ∃ pc, Execution.Within M.here (rs id).support M.dispatch s pc ∧ pc.prefixes = word :=
  and_congr_right fun hs => Proofs.infinite_iff w hs word

/-- At least one maximal behavior exists. Different choices can realize
different cases from the same admitted input. -/
theorem regions_cases {rs : R → Region S L B} {id : R}
    (w : M.Closed src (rs id)) (hs : (rs id).admit s) :
    (∃ es y, M.regions src rs id s es y) ∨
    (∃ es t, M.regionsBlocked src rs id s es t) ∨
    (∃ word, M.regionsInfinite src rs id s word) :=
  Proofs.regions_cases w hs

/-- Splitting or regrouping paths preserves all three behaviors at a common
admitted input. The two families may also admit different independent entries. -/
theorem regions_split {B' R' : Type} {src' : B' → Source L I}
    {rs : R → Region S L B} {rs' : R' → Region S L B'} {i : R} {j : R'}
    (w : M.Closed src (rs i)) (w' : M.Closed src' (rs' j))
    (hs : (rs i).admit s) (hs' : (rs' j).admit s) (eq : (rs i).support = (rs' j).support) :
    M.regions src rs i s = M.regions src' rs' j s ∧
    M.regionsBlocked src rs i s = M.regionsBlocked src' rs' j s ∧
    M.regionsInfinite src rs i s = M.regionsInfinite src' rs' j s := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp only [regions_closed_iff w, regions_closed_iff w', regionsBlocked_iff w,
      regionsBlocked_iff w', regionsInfinite_iff w, regionsInfinite_iff w', hs, hs', eq]

end ISA
end Silmaril.Machine.Block.Paths
