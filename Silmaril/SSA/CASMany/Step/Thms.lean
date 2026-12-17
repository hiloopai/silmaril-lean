module

public import Silmaril.SSA.CASMany.Defs
import Silmaril.Proofs.SSA.CASMany.RA
import Silmaril.Proofs.SSA.CASMany.SC

/-! Exact simulation in both directions on the original CAS pools. -/

public section
namespace SSA.CASMany

open RAV CASOutcomes Silmaril.SSA.MixedSCBounds
variable {A : Type} {l : A} {t k : ℕ} {h : Hist A} {P : RA.View A}

/-- Unfold the original iteration at either reply. -/
theorem round (l : A) (x : Val A) :
    loop l x = Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), (l, x, Atomic.vsucc x)⟩
      (Sum.elim (loop l) fun _ => Tree.ret x) :=
  Proofs.round l x

theorem Numbered.one (ht : 0 < t) (hp : P.ts l = t) :
    Numbered l t 0 (Hist.one t ht (.num 0, P)) :=
  Proofs.numbered_one ht hp

theorem Numbered.latest (hlog : Numbered l t k h) : h.lastVal = .num k ∧ h.last.2.ts l = t + k :=
  Proofs.last hlog

theorem Numbered.decode (hlog : Numbered l t k h) {u : ℕ} {y : Val A} (msg : h.msg u = some (y, P)) :
    ∃ j ≤ k, u = t + j ∧ y = .num j ∧ P.ts l = u :=
  Proofs.decode hlog msg

variable [DecidableEq A] [Infinite A] {m n : Mem A} {V U : RA.View A} {x : Val A} {w : ℕ}

/-- The unique linearization point for an expectation equal to the count. -/
theorem success (atLoc : m.val l = some ⟨h⟩) (log : Numbered l t w h) (time : V.ts l = t + k) :
    Step l (.num k) (.num (k + 1)) V m (.inr .unit) U n ↔
      k = w ∧ U = Atomic.casVw l V h.last h.lastTs ∧
      n = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (.num (k + 1), U)⟩ :=
  Proofs.success atLoc log time

/-- Exactly the interval of later messages, including intermediate values. -/
theorem mismatch (atLoc : m.val l = some ⟨h⟩) (log : Numbered l t w h)
    (time : V.ts l = t + k) (le : k ≤ w) :
    Step l (.num k) (.num (k + 1)) V m (.inl x) U n ↔
      n = m ∧ ∃ j P, k < j ∧ j ≤ w ∧ x = .num j ∧
        h.msg (t + j) = some (x, P) ∧ U = V ⊔ P ∧ U.ts l = t + j :=
  Proofs.mismatch atLoc log time le

variable {s : Finset (Thr A)} {b c : Tally (Thr A)} {i : Thr A} {d e : Pool A × Views A}
    {frame : Mem A} {B : Finset A} {r : Val A ⊕ PUnit.{1}} {σ τ : Pool A} {sc : Bool}

omit [Infinite A] in
/-- Locate the CAS of any pending worker in the actual pool. -/
theorem offer (hs : Roster l s b σ) (v : Valid s b) (hi : i ∈ b.pending) :
    σ.tree i = some (Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), (l, Val.num (b.value i), Val.num (b.value i + 1))⟩
      (Sum.elim (loop l) fun _ => Tree.ret (.num (b.value i)))) :=
  Proofs.offer hs v hi

theorem Roster.update (hs : Roster l s b σ) (v : Valid s b) (tr : Turn sc b i c) :
    Roster l s c (σ.setTree i (c.code l i)) :=
  Proofs.update hs v tr

/-- Invert every pool step, identifying the worker, action, reply and updated history. -/
theorem ra_step (inv : RState l s t frame b d m) (v : Valid s b) :
    RPoolStep (Atomic.mach A) d m B e n ↔ B = ∅ ∧ ∃ i c U, Turn false b i c ∧
      Step l (.num (b.value i)) (.num (b.value i + 1)) (d.2.view i) m (c.reply i) U n ∧
      e = (d.1.setTree i (c.code l i), d.2.setView i U) ∧ RState l s t frame c e n :=
  Proofs.ra_step inv v

/-- Conversely every permitted turn has an actual RA action and pool step. -/
theorem ra_realize (inv : RState l s t frame b d m) (v : Valid s b) (tr : Turn false b i c) :
    ∃ U n, let e := (d.1.setTree i (c.code l i), d.2.setView i U)
      Step l (.num (b.value i)) (.num (b.value i + 1)) (d.2.view i) m (c.reply i) U n ∧
      RPoolStep (Atomic.mach A) d m ∅ e n ∧ RState l s t frame c e n :=
  Proofs.ra_realize inv v tr

variable (h : Heap A) {g : Heap A}

theorem sc_compare (tr : Turn true b i c) :
    (strong A).ActStep ⟨.inr .cas, (l, .num (b.value i), .num (b.value i + 1))⟩
      (h.set l (.num b.writes)) B r g ↔
    B = ∅ ∧ r = c.reply i ∧ g = h.set l (.num c.writes) :=
  Proofs.sc_compare h tr

/-- Strong SC realizes exactly the turns that read the latest value. -/
theorem sc_step (hs : Roster l s b σ) (v : Valid s b) :
    (strong A).PoolStep σ (h.set l (.num b.writes)) B τ g ↔ B = ∅ ∧ ∃ i c, Turn true b i c ∧
      τ = σ.setTree i (c.code l i) ∧ g = h.set l (.num c.writes) :=
  Proofs.sc_step h hs v

end SSA.CASMany
