module

public import Silmaril.SSA.RAHistoryCompression.Defs
import Silmaril.Proofs.SSA.RAHistoryCompression.Boundary
import Silmaril.Proofs.SSA.RAHistoryCompression.Isolation
import Silmaril.Proofs.SSA.RAHistoryCompression.Invariant

/-!
# Non-atomic history compression for Neel Krishnaswami's concurrent SSA

Silmaril's proofs for a specialization of RA-F. Start with
`trace_iff` and `reachesFault_iff`. See
`docs/projects/compilers/ssa-v2/comparisons/ra-f.md` for the observation,
the relation to iGPS and the limits of the result.
-/

public section

namespace SSA.RAF

open Nom
variable {A I : Type} {j : Log A} {J K : Archive A} {U V W Z : RA.View A}
  {x : A} {v : Val A} {a s t : ℕ}

/-! ## Non-atomic access rules -/

/-- Both bounds of Read-na force the observed clock and the message to be the latest. -/
theorem reads_iff (hb : j.bounded) (he : j.tip ≠ none) :
    j.reads s v W ↔ s = j.na ∧ j.tip = some (.data v, W) :=
  Proofs.reads_iff hb he

/-- The Write-na freshness test uses only the maximum, even on a long history. -/
theorem writes_iff (hb : j.bounded) (he : j.tip ≠ none) :
    j.writes s t ↔ j.na ≤ s ∧ j.na < t :=
  Proofs.writes_iff hb he

/-- Race-II and Race-I agree when the latest message is non-atomic. -/
theorem raceII_iff (hb : j.bounded) (he : j.tip ≠ none) :
    (∃ t, j.msgs.msg t ≠ none ∧ s < t) ↔ s < j.na :=
  Proofs.raceII_iff hb he

/-- A justified view cannot be ahead of the last non-atomic message in this fragment. -/
theorem view_bound (h : Justified J U) (hb : (J x).bounded) : U.ts x ≤ (J x).na :=
  Proofs.view_bound h hb

/-- An idle thread retains its view relation when the archive grows. -/
theorem views_mono (h : Extends J K) (hv : Views J U V) : Views K U V :=
  Proofs.views_mono h hv

variable {i : I} {e : Event A} {T S T' S' : Table I A} {es : List (Label I A)}

section Tables
variable [DecidableEq I]

/-- One thread at the empty view on each side. -/
theorem initial_tables (i : I) :
    Tables (fun (_ : A) => .empty) (FMap.single i .zero) (FMap.single i .zero) :=
  Proofs.initial_tables i

end Tables

variable [DecidableEq A]

/-- Joining publications preserves the relation, even with retired locations. -/
theorem views_join (h : Views J U V) (k : Views J W Z) : Views J (U ⊔ W) (V ⊔ Z) :=
  Proofs.views_join h k

/-- A successful action cannot trigger one of the coalesced errors. -/
theorem success_excludes_fault (step : FullStep J U e K W) : ¬FullFault J U e :=
  Proofs.success_excludes_fault step

/-- A read faults exactly when it has no successful result of any value. -/
theorem read_fault_iff (hj : Justified J U) (hb : (J x).bounded) (v : Val A) :
    FullFault J U (.read x v) ↔ ¬∃ b K W, FullStep J U (.read x b) K W :=
  Proofs.read_fault_iff hj hb v

/-- A write faults exactly when no successful timestamp exists. -/
theorem write_fault_iff (hb : (J x).bounded) (v : Val A) :
    FullFault J U (.write x v) ↔ ¬∃ K W, FullStep J U (.write x v) K W :=
  Proofs.write_fault_iff hb v

/-- The same criterion holds for the deletion marker. -/
theorem free_fault_iff (hb : (J x).bounded) :
    FullFault J U (.free x) ↔ ¬∃ K W, FullStep J U (.free x) K W :=
  Proofs.free_fault_iff hb

/-! ## Allocation, lifetime and initialization -/

/-- The two Write-na conditions at a virgin address reduce to strict timestamp order. -/
theorem alloc_times (hx : J x = .empty) :
    ((J x).writes (U.ts x) a ∧ (push J U x a .allocated x).writes ((U.set x a).ts x) t) ↔
      0 < a ∧ a < t :=
  Proofs.alloc_times hx

/-- With zero reserved for bottom, the first initialized message has clock at least 2. -/
theorem alloc_stamp (s : FullStep J U (.alloc x v) K W) : 2 ≤ W.ts x :=
  Proofs.alloc_stamp s

/-- A deletion marker strictly advances the reference clock of the freeing thread. -/
theorem free_advances (hj : Justified J U) (hb : (J x).bounded)
    (step : FullStep J U (.free x) K W) : (K x).dead ∧ U.ts x < W.ts x :=
  Proofs.free_advances hj hb step

/-- Archive invariants hold after an action by a thread with a justified view. -/
theorem preserve (wf : WellFormed J) (ju : Justified J U) (step : FullStep J U e K W) :
    Extends J K ∧ WellFormed K ∧ Justified K W :=
  Proofs.preserve wf ju step

section Schedule
variable [DecidableEq I]

/-- Every publication and thread view remains justified. No compact execution is needed. -/
theorem preserve_trace (wf : WellFormed J) (hj : ∀ i U, T.val i = some U → Justified J U)
    (run : Trace FullStep J T es K S) :
    WellFormed K ∧ ∀ i W, S.val i = some W → Justified K W :=
  Proofs.preserve_trace wf hj run

/-- From a single initial thread, these invariants require no trace freshness premise. -/
theorem from_empty {i : I} (run : Trace FullStep (fun _ => .empty) (FMap.single i .zero) es K S) :
    WellFormed K ∧ ∀ j W, S.val j = some W → Justified K W :=
  Proofs.from_empty run

/-- Move initialization before an independent interval, preserving the exact final state. -/
theorem collapse_initialization (parent : T.val i = some U) (hx : J x = .empty)
    (ha : (J x).writes (U.ts x) a)
    (gap : Trace FullStep (push J U x a .allocated) (T.insert i (U.set x a)) es K S)
    (ind : ∀ l ∈ es, l.independent i x) (ht : (K x).writes ((U.set x a).ts x) t) :
    S.val i = some (U.set x a) ∧
      Trace FullStep J T (.act i (.alloc x v) :: es)
        (push K (U.set x a) x t (.data v)) (S.insert i ((U.set x a).set x t)) :=
  Proofs.collapse_initialization parent hx ha gap ind ht

end Schedule

/-- Fork during initialization. The child reads only afterward, yet has a stale clock. -/
theorem fork_before_init [DecidableEq I] {T : Table I A} {i j : I} (hp : T.val i = some U)
    (hf : T.val j = none) (hx : J x = .empty) (ha : 0 < a) (ht : a < t) (v : Val A) :
    let P := push J U x a .allocated
    let W := U.set x a
    (J x).writes (U.ts x) a ∧ (P x).writes (W.ts x) t ∧
      ∃ S, Trace FullStep P (T.insert i W) [.fork i j] P S ∧ S.val i = some W ∧
        (S.insert i (W.set x t)).val j = some W ∧ FullFault (initAt J U x a t v) W (.read x v) :=
  Proofs.fork_before_init hp hf hx ha ht v

/-! ## Correspondence with the compact SSA memory -/

variable [Infinite A] {D E : Finset A} {m n : RAV.Mem A} {c : RAV.Hist A}

/-- Empty archive and compact memory need no reserved names. -/
theorem initial : Related (∅ : Finset A) (fun _ => .empty) FMap.empty :=
  Proofs.initial

/-- Every name in a related compact view is already reserved. -/
theorem view_names (h : Related D J m) (k : Views J U V) : supp (𝔸 := A) V ⊆ D :=
  Proofs.view_names h k

/-- Compact absence corresponds to a virgin address or a deletion marker. -/
theorem absent_iff (h : Related D J m) (x : A) :
    m.val x = none ↔ J x = .empty ∨ (J x).dead :=
  Proofs.absent_iff h x

/-- The suffix at or above the last non-atomic write is exactly the compact singleton,
up to the clock embedding and the publication relation. -/
theorem live_suffix (h : Related D J m) (he : m.val x = some ⟨c⟩) :
    ∃ W, Views J W c.lastVw ∧ (J x).na = stamp c.lastTs ∧
      (∀ s, c.msg s ≠ none ↔ s = c.lastTs) ∧
      ∀ u, (J x).na ≤ u → (J x).msgs.msg u =
        if u = stamp c.lastTs then some (.data c.lastVal, W) else none :=
  Proofs.live_suffix h he

/-- Expand any admitted compact outcome, preserving the event and its returned data. -/
theorem expand (h : Related D J m) (k : Views J U V) (ok : e.allowed D)
    (step : CompactStep m V e n Z) :
    ∃ K W, FullStep J U e K W ∧ Extends J K ∧ Related (e.reserve D) K n ∧ Views K W Z :=
  Proofs.expand h k ok step

/-- Compress any admitted reference outcome, for all choices of marker timestamps. -/
theorem compress (h : Related D J m) (k : Views J U V) (ok : e.allowed D)
    (step : FullStep J U e K W) :
    ∃ n Z, CompactStep m V e n Z ∧ Extends J K ∧ Related (e.reserve D) K n ∧ Views K W Z :=
  Proofs.compress h k ok step

/-- Invalid or racy accesses are exactly the faults of the actual SSA action. -/
theorem fault_iff (h : Related D J m) (k : Views J U V) (e : Event A) :
    CompactFault m V e ↔ FullFault J U e :=
  Proofs.fault_iff h k e

section Schedule
variable [DecidableEq I]

/-- Preserve every label and relate the endpoints of a compact memory trace. -/
theorem expand_trace (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E)
    (run : Trace CompactStep m S es n S') :
    ∃ K T', Trace FullStep J T es K T' ∧ Extends J K ∧ Related E K n ∧ Tables K T' S' :=
  Proofs.expand_trace h k ok run

/-- Relate the endpoints in the other direction without discarding the old reference messages. -/
theorem compress_trace (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E)
    (run : Trace FullStep J T es K T') :
    ∃ n S', Trace CompactStep m S es n S' ∧ Extends J K ∧ Related E K n ∧ Tables K T' S' :=
  Proofs.compress_trace h k ok run

/-- Both machines admit the same finite observations under the stated name discipline. -/
theorem trace_iff (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E) :
    (∃ n S', Trace CompactStep m S es n S') ↔ (∃ K T', Trace FullStep J T es K T') :=
  Proofs.trace_iff h k ok

/-- Existence of a fault after the specified successful prefix agrees in both directions. -/
theorem reachesFault_iff (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E)
    (i : I) (e : Event A) :
    ReachesFault CompactStep CompactFault m S es i e ↔ ReachesFault FullStep FullFault J T es i e :=
  Proofs.reachesFault_iff h k ok i e

end Schedule

/-! ## Distinguishing observations -/

/-- SSA admits time 1 for initialized allocation. Literal equality of the two clocks fails. -/
theorem alloc_one (x : A) (n : ℕ) :
    CompactStep .empty .zero (.alloc x (.num n))
      (RAV.wr .empty x 1 Nat.one_pos (.num n) .zero) (RA.View.zero.set x 1) ∧
      ¬∃ K W, FullStep (fun _ => .empty) .zero (.alloc x (.num n)) K W ∧ W.ts x = 1 :=
  Proofs.alloc_one x n

/-- A fork after initialized compact allocation never exhibits the fault in `fork_before_init`. -/
theorem alloc_then_fork_safe [DecidableEq I] (m : RAV.Mem A) (T : Table I A)
    (i j : I) (x : A) (v : Val A) :
    ¬ReachesFault CompactStep CompactFault m T [.act i (.alloc x v), .fork i j] j (.read x v) :=
  Proofs.alloc_then_fork_safe m T i j x v

/-- If the parent writes again after forking, the child can fault on either machine. -/
theorem stale_after_fork (x : A) :
    let T : Table ℕ A := FMap.single 0 .zero
    let es : List (Label ℕ A) := [.act 0 (.alloc x (.num 0)), .fork 0 1, .act 0 (.write x (.num 1))]
    ReachesFault CompactStep CompactFault .empty T es 1 (.read x (.num 1)) ∧
      ReachesFault FullStep FullFault (fun _ => .empty) T es 1 (.read x (.num 1)) :=
  Proofs.stale_after_fork x

end SSA.RAF
