module

public import Silmaril.SSA.RADKL.Bridge.Defs
import Silmaril.Proofs.SSA.RADKL.Order

/-! New comparison of Neel Krishnaswami's pinned RA orders with closed
read-only inclusion. See [the guide](../../../../docs/projects/compilers/ssa-v2/comparisons/ra-dkl.md). -/

@[expose] public section

namespace SSA.RADKL

open Nom Machine Silmaril.SSA.RAMovingFrame

variable {n : ℕ} {V X Y : Type} {μ : Mem n V} {a b : View n} {c : Tick n}

theorem lower_load (i : Fin n) :
    lower (Code.load (V := V) i) = Tree.op (⟨.read, (n, i.val)⟩ : (raSig ℕ V).Act) := rfl

theorem lower_bind (p : Code n V X) (k : X → Code n V Y) :
    lower (p.bind k) = Tree.bind (lower p) (fun x => lower (k x)) := Proofs.lower_bind p k

theorem ranks_rank (μ : Mem n V) : Ranks (rank μ) μ := Proofs.ranks_rank μ

variable [Nominal ℕ V] {h l u : RA.WStore ℕ V}

/-- All valid initial states are representable, including those with negative
or fractional timestamps. Take the canonical rank if no clock is specified. -/
theorem represents_exists (hm : ValidMem μ) (ha : Down μ a) (ord : Ranks c μ) :
    ∃ h, Represents c μ a h := Proofs.represents_exists hm ha ord

/-- A compatible frame cannot replace an owned history. -/
theorem Represents.frame (rep : Represents c μ a h) (j : SepAlg.Join h l u) :
    Represents c μ a u := Proofs.frame rep j

variable [Nominal ℕ X] {p q : Code n V X} {r : X} {B : Finset ℕ}

theorem safe (p : Code n V X) (rep : Represents c μ a h) :
    ¬ (raW ℕ V).Faults (lower p) h ∧ ¬ (raW ℕ V).Diverges (lower p) h :=
  Proofs.safe p rep

variable [Finite V]

theorem supported (p : Code n V X) : Tree.FinSupp ℕ (lower p) := Proofs.supported p

/-- Every exact evaluation is realized, including its actual final view. -/
theorem realize (rep : Represents c μ a h) (ev : Eval μ p a b r) :
    ∃ l, (raW ℕ V).Exits (lower p) h ∅ r l ∧ Represents c μ b l ∧ Unchanged n h l :=
  Proofs.realize rep ev

/-- Precise characterization of raw exits, before quotienting by private names. -/
theorem exits_iff (rep : Represents c μ a h) :
    (raW ℕ V).Exits (lower p) h B r l ↔
      B = ∅ ∧ ∃ b, Eval μ p a b r ∧ Represents c μ b l ∧ Unchanged n h l :=
  Proofs.exits_iff rep

/-- The store represents the *closing* memory with the *initial* view.
Every valid interrupted trace corresponds to an exit bounded by the final view. -/
theorem trace_iff_exit {xs : List (Mem n V)} {w : View n} (rep : Represents c μ a h) :
    denote p a (xs ++ [μ]) w r ↔ Valid a (xs ++ [μ]) w ∧
      ∃ b l, (raW ℕ V).Exits (lower p) h ∅ r l ∧ Represents c μ b l ∧ b ≤ w :=
  Proofs.trace_iff_exit rep

/-- The pinned order tests exact final views and values. -/
theorem refAt_iff (rep : Represents c μ a h) :
    (raW ℕ V).RefAt (lower p) (lower q) h ↔ ∀ b r, Eval μ p a b r → Eval μ q a b r :=
  Proofs.refAt_iff rep

/-- The specification can finish behind the implementation in the log order. -/
theorem logRefAt_iff (rep : Represents c μ a h) :
    LogRefAt false (lower p) (lower q) h ↔
      ∀ b r, Eval μ p a b r → ∃ d, Eval μ q a d r ∧ d ≤ b := Proofs.logRefAt_iff rep

/-- Full interruptions in the read fragment correspond to a fixed-state
view comparison quantified over all compatible stores. -/
theorem included_iff_log : Included p q ↔
    ∀ h ∈ compatible n V, LogRefAt false (lower p) (lower q) h :=
  Proofs.included_iff_log

/-- Exact refinement quantifies over all frames of all compatible stores. -/
theorem refines_iff :
    (raW ℕ V).Refines (lower p) (lower q) (compatible n V) ↔
      ∀ μ a b r, ValidMem μ → Down μ a → Eval μ p a b r → Eval μ q a b r :=
  Proofs.refines_iff

/-- §9.5(g), exact to closed, on the read-only fragment. -/
theorem refines_included (ref : (raW ℕ V).Refines (lower p) (lower q) (compatible n V)) :
    Included p q :=
  included_iff.mpr fun μ a b r hm ha ev => ⟨b, refines_iff.mp ref μ a b r hm ha ev, le_rfl⟩

/-- The moving-frame order also implies inclusion on this domain. -/
theorem along_included (ref : ∀ h ∈ compatible n V, (raW ℕ V).RefAlong (lower p) (lower q) h) :
    Included p q := by
  refine included_iff_log.mpr fun h ⟨c, μ, a, rep⟩ => ?_
  exact refAt_log false (Proofs.along_refAt rep (ref h ⟨c, μ, a, rep⟩))

/-- Reusing the first of two consecutive loads at the same key is safe
even for the exact order. Both replies may be used by the continuation. -/
theorem reuse_read (i : Fin n) (f : V → V → Code n V X) :
    (raW ℕ V).Refines (lower (.ask i fun v => f v v))
      (lower (.ask i fun v => .ask i (f v))) (compatible n V) :=
  Proofs.reuse_read i f

/-- A common supported pinned continuation may use the full RA signature. -/
theorem Included.ra_bind [Nominal ℕ Y] {f : X → Tree (raSig ℕ V).R Y} {s : Finset ℕ}
    (inc : Included p q) (hf : FunSupports (↑s : Set ℕ) f) (ok : h ∈ compatible n V) :
    LogRefAt false (Tree.bind (lower p) f) (Tree.bind (lower q) f) h := by
  obtain ⟨_, hs⟩ := supported p
  exact logRefAt_bind_left hs hf (included_iff_log.mp inc h ok)

/-- Pinned parallel contexts with a safe peer on a separate part. -/
theorem Included.ra_inter [Nominal ℕ Y] {t : Tree (raSig ℕ V).R Y} {D : Finset ℕ}
    (inc : Included p q) (rep : Represents c μ a h) (j : SepAlg.Join h l u)
    (peer : ¬ (raW ℕ V).Faults t l) (kp : Known D (lower p) t u) (kq : Known D (lower q) t u) :
    LogRefAt false (raWSched.inter (lower p) t) (raWSched.inter (lower q) t) u :=
  logRefAt_inter (included_iff_log.mp inc u ⟨c, μ, a, rep.frame j⟩)
    (safe p rep).1 (safe q rep).1 peer j kp kq

end SSA.RADKL
