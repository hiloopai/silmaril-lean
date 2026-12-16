module

public import Silmaril.SSA.SegmentCoverage.Defs
import Silmaril.Proofs.SSA.SegmentCoverage.Unit

/-!
# A missing coverage premise in the first segment proposal

New comparison for Neel Krishnaswami's `notes/lab-assertions-monad.md`
§2, Proposition 1. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace Silmaril.SSA.SegmentCoverage

theorem ret_conditions {X : Type} (x : X) : Conditions (ret x) := by
  constructor <;> simp [ret]

theorem finiteOnly_conditions : Conditions finiteOnly := by
  constructor <;> simp [finiteOnly]

/-- Return can wait through the infinite frame sequence without calling the continuation. -/
theorem left_unit_iff {X Y : Type} (x : X) (k : X → OneFrame Y) (hk : Conditions (k x)) :
    bind (ret x) k = k x ↔ (k x).infinite :=
  Proofs.left_unit_iff x k hk

theorem left_unit_fails : bind (ret ()) (fun _ => finiteOnly) ≠ finiteOnly :=
  (left_unit_iff () (fun _ => finiteOnly) finiteOnly_conditions).mp

open _root_.SSA.Seg

/-- In the pinned Lean model left stability under waiting forces every
infinite sequence of environment moves with infinitely many marks to be observed. -/
theorem wait_infinite {S L X U : Type} (st : S → L) (mv : S → Bool → S → Prop)
    (u : U) (s : StObs (divAt st) X) (h : (wait st mv u).bind (fun _ => s) = s)
    {p : S} (hi : MInf mv p) : (s.run p).inf := by
  rw [← h]
  exact Or.inl hi

/-- Positions count repetitions of the same frame. Every move is observed. -/
@[expose] def tick (n : ℕ) (marked : Bool) (m : ℕ) : Prop := marked = true ∧ m = n + 1

theorem tick_infinite (n : ℕ) : MInf tick n :=
  ⟨fun _ => True, trivial, fun k _ =>
    ⟨_, k + 1, Moves.head (b := true) ⟨rfl, rfl⟩ (.refl _), rfl, trivial⟩⟩

/-- No pinned plain segment has the infinite-coverage field of `finiteOnly`
in the environment that counts moves. -/
theorem segPlain_infinite {A U X : Type} [DecidableEq A] [_root_.SSA.Nom.Nominal A U]
    [_root_.SSA.Nom.Nominal A X] (u : U) (s : (segPlain A id tick u).T X) (n : ℕ) :
    (s.val.run n).inf :=
  wait_infinite id tick u s.val s.property.1 (tick_infinite n)

end Silmaril.SSA.SegmentCoverage
