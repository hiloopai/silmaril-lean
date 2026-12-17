module

public import Silmaril.SSA.CASCounterPair.Schedule.Defs
import Silmaril.Proofs.SSA.CASCounterPair.Tails

/-! Concrete linearization of Neel Krishnaswami's increment in this pool.
The first success returns 0 and the second 1, to their own continuations. -/

public section
namespace SSA.CASCounterPair

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type}

/-- Source iteration, with both possible reply tags. A failed comparison
retries with the observed value. A successful one passes the number replaced. -/
theorem round (l a : A) (i : Side) (x : Val A) :
    attempt l a i x = Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), (l, x, Atomic.vsucc x)⟩
      (Sum.elim (attempt l a i) fun _ => finish a i x) :=
  Proofs.round l a i x

/-- All three comparisons in order. There is exactly one retry and it
belongs to the other thread. These are precisely the edges in the two
pool step equivalences below. -/
theorem order {p q r : Phase} (w : Next .race p) (m : Next p q) (s : Next q r) :
    ∃ f : Side, p = .won f ∧ q = .retry f ∧ r = .both f ∧
      Turn .race f 0 p ∧ Turn p f.other 0 q ∧ Turn q f.other 1 r := by
  cases w; cases m; cases s
  exact ⟨_, rfl, rfl, rfl, .win _, .miss _, .hit _⟩

/-- In the original iteration, a left tag finishes the loop and a right
tag repeats it. These are the actual continuations of the three CAS
replies, before the caller consumes or drops a returned number. -/
theorem linearize (f : Side) :
    Atomic.incrCont (𝔸 := A) (Atomic.CASUse.IFml A) (.num 0) (Phase.race.reply 0) = Tree.ret (.inl (.num 0)) ∧
    Atomic.incrCont (𝔸 := A) (Atomic.CASUse.IFml A) (.num 0) ((Phase.won f).reply 0) = Tree.ret (.inr (.num 1)) ∧
    Atomic.incrCont (𝔸 := A) (Atomic.CASUse.IFml A) (.num 1) ((Phase.retry f).reply 1) = Tree.ret (.inl (.num 1)) :=
  ⟨rfl, rfl, rfl⟩

/-- There are two distinct scheduled identities even before imposing freshness. -/
theorem distinct (a : A) (f : Side) : f.id a ≠ f.other.id a := by
  cases f <;> intro e <;> cases e

variable [DecidableEq A] [Infinite A] (l a : A) (m : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t)
    {p q : Phase} {i : Side} {k : ℕ} {B : Finset A} {b : Val A ⊕ PUnit.{1}} {U : RA.View A} {n : Mem A}

/-- Identify each actor and CAS on the actual thread roster. -/
theorem scheduled (tr : Turn p i k q) :
    (p.pool l a).tree (i.id a) = some (attempt l a i (.num k)) :=
  (Proofs.spinning (Proofs.turn_slot tr)).trans (congrArg some (round l a i (.num k)).symm)

/-- Invert an actual CAS offer in the pool. This identifies the actor,
the location, both operands and the entire continuation. -/
theorem cas_offer {j : Thr A} {arg : A × Val A × Val A} {K : Val A ⊕ PUnit.{1} → Code A} :
    (p.pool l a).tree j = some (Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), arg⟩ K) ↔
    ∃ i k q, Turn p i k q ∧ j = i.id a ∧ arg = (l, .num k, .num (k + 1)) ∧
      K = Sum.elim (attempt l a i) (fun _ => finish a i (.num k)) :=
  Proofs.cas_offer l a

omit [Infinite A] in
/-- The contender sees the timestamp of its expectation. This need not
be the timestamp of the latest publication. -/
theorem turn_view (tr : Turn p i k q) :
    (p.views V l a t).view (i.id a) = V.set l (t + k) :=
  Proofs.turn_view V l a t tr

/-- Exact RA response, memory and view on every turn, including the
loser's first comparison at the old view. -/
theorem ra_turn (tr : Turn p i k q) :
    (Atomic.mach A).ActStep ⟨.inr .cas, ((l, .num k, .num (k + 1)), (p.views V l a t).view (i.id a))⟩
      (p.mem m V l t ht) B (b, U) n ↔
    B = ∅ ∧ b = p.reply k ∧ U = V.set l (t + k + 1) ∧ n = q.mem m V l t ht :=
  Proofs.ra_turn V l a t ht m tr

theorem sc_turn (h : Heap A) {g : Heap A} (tr : Turn p i k q) :
    (strong A).ActStep ⟨.inr .cas, (l, .num k, .num (k + 1))⟩ (p.heap h l) B b g ↔
      B = ∅ ∧ b = p.reply k ∧ g = q.heap h l :=
  Proofs.sc_turn l h tr

/-- All legal RA pool steps between fork and return, in both directions. -/
theorem ra_step {d : Pool A × Views A} :
    RPoolStep (Atomic.mach A) (p.pool l a, p.views V l a t) (p.mem m V l t ht) B d n ↔
      B = ∅ ∧ ∃ q, Next p q ∧ d = (q.pool l a, q.views V l a t) ∧ n = q.mem m V l t ht :=
  Proofs.ra_step l a m V t ht

/-- Strong SC has exactly the same transitions at the heap of last values. -/
theorem sc_step (h : Heap A) {d : Pool A} {g : Heap A} :
    (strong A).PoolStep (p.pool l a) (p.heap h l) B d g ↔
      B = ∅ ∧ ∃ q, Next p q ∧ d = q.pool l a ∧ g = q.heap h l :=
  Proofs.sc_step l a h

/-- Exactly one mismatch separates the two successful CAS steps.
No scheduling or freshness premise is needed at the post-fork state. -/
theorem ra_three {C D : Finset A} {u v w : Mem A} {d e f : Pool A × Views A} :
    (RPoolStep (Atomic.mach A) (Phase.race.pool l a, Phase.race.views V l a t)
        (Phase.race.mem m V l t ht) B d u ∧
      RPoolStep (Atomic.mach A) d u C e v ∧ RPoolStep (Atomic.mach A) e v D f w) ↔
    B = ∅ ∧ C = ∅ ∧ D = ∅ ∧ ∃ i,
      d = ((Phase.won i).pool l a, (Phase.won i).views V l a t) ∧ u = (Phase.won i).mem m V l t ht ∧
      e = ((Phase.retry i).pool l a, (Phase.retry i).views V l a t) ∧ v = u ∧
      f = ((Phase.both i).pool l a, (Phase.both i).views V l a t) ∧ w = (Phase.both i).mem m V l t ht :=
  Proofs.ra_three l a m V t ht

/-- The same two concrete paths in the view-free pool. -/
theorem sc_three (h : Heap A) {C D : Finset A} {u v w : Heap A} {d e f : Pool A} :
    ((strong A).PoolStep (Phase.race.pool l a) (Phase.race.heap h l) B d u ∧
      (strong A).PoolStep d u C e v ∧ (strong A).PoolStep e v D f w) ↔
    B = ∅ ∧ C = ∅ ∧ D = ∅ ∧ ∃ i,
      d = (Phase.won i).pool l a ∧ u = h.set l (.num 1) ∧
      e = (Phase.retry i).pool l a ∧ v = u ∧
      f = (Phase.both i).pool l a ∧ w = h.set l (.num 2) :=
  Proofs.sc_three l a h

/-- Every phase has a counted RA exit for each allowed winner, and only
those exits. Once the first CAS succeeds the return is fixed. -/
theorem ra_tail {d : ℕ} {x : Val A} :
    RPoolExitsN9BA (Atomic.mach A) d (p.pool l a, p.views V l a t) (p.mem m V l t ht) B x U n ↔
      d = p.remaining ∧ B = ∅ ∧ (∃ f, p.allows f ∧ x = .num f.result) ∧
        U = V.set l (t + 2) ∧ n = m.insert l ⟨CASCounterTermination.history V l t ht 2⟩ :=
  Proofs.ra_tail l a m V t ht

/-- Strong SC has the same remaining steps and allowed winners. -/
theorem sc_tail (h : Heap A) {d : ℕ} {x : Val A} {g : Heap A} :
    (strong A).PoolExitsN d (p.pool l a) (p.heap h l) B x g ↔
      d = p.remaining ∧ B = ∅ ∧ (∃ f, p.allows f ∧ x = .num f.result) ∧ g = h.set l (.num 2) :=
  Proofs.sc_tail l a h

open Nom

/-- Allocation may choose any fresh name and positive time. -/
theorem ra_alloc (m : Mem A) (V : RA.View A) {d : Pool A × Views A} {n : Mem A} :
    RPoolStep (Atomic.mach A) (St.init (program A), Views.init V) m B d n ↔
      ∃ l t, ∃ ht : 0 < t, B = {l} ∧ l ∉ supp m ∪ supp V ∧
        d = (St.init (Tree.forget (contend l)), Views.init (V.set l t)) ∧
        n = wr m l t ht (.num 0) V :=
  Proofs.ra_alloc m V

/-- The new child inherits the parent view and shares the same location. -/
theorem ra_fork (m : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t) (hl : l ∉ supp m ∪ supp V)
    {d : Pool A × Views A} {n : Mem A} :
    RPoolStep (Atomic.mach A) (St.init (Tree.forget (contend l)), Views.init (V.set l t))
      (wr m l t ht (.num 0) V) B d n ↔
      ∃ a, B = {a} ∧ a ∉ insert l (supp m ∪ supp V) ∧
        d = (Phase.race.pool l a, Phase.race.views V l a t) ∧ n = Phase.race.mem m V l t ht :=
  Proofs.ra_fork l m V t ht hl

/-- Strong SC allocates using the support of the initial heap. -/
theorem sc_alloc (h : Heap A) {d : Pool A} {g : Heap A} :
    (strong A).PoolStep (St.init (program A)) h B d g ↔
      ∃ l, B = {l} ∧ l ∉ supp h ∧ d = St.init (Tree.forget (contend l)) ∧ g = h.set l (.num 0) :=
  Proofs.sc_alloc h

/-- The thread name must also avoid the allocated address. -/
theorem sc_fork (h : Heap A) (hl : l ∉ supp h) {d : Pool A} {g : Heap A} :
    (strong A).PoolStep (St.init (Tree.forget (contend l))) (h.set l (.num 0)) B d g ↔
      ∃ a, B = {a} ∧ a ∉ insert l (supp h) ∧ d = Phase.race.pool l a ∧ g = Phase.race.heap h l :=
  Proofs.sc_fork l h hl

end SSA.CASCounterPair
