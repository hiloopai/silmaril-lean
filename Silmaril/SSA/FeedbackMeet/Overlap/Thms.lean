module

public import Silmaril.SSA.FeedbackMeet.Overlap.Defs
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Controls
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Join
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Project
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Runs
import Silmaril.SSA.HandlerChains.Thms

/-! # Binary meet across a persistent 0/1 conflict

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Overlap

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)
open Nom RuleCorrespondence

/-- The argument and the owned key are completely independent. -/
theorem sample (i : Bool) (φ : Fx) (a k : ℕ) :
    Heap.single k (.num (if i then 1 else 0)) ∈ (record i φ).at () (.inl a) :=
  ⟨k, rfl⟩

/-- Derive each premise using just the two frontier comparisons. -/
theorem side (i : Bool) (φ : Fx) : D (.eqLab out (loop false) (loop true) (record i φ)) :=
  Proofs.side i φ

/-- Combine the two premises by using the explicit recursive calls. -/
theorem joined (φ ψ : Fx) :
    D (.eqLab out (loop false) (loop true) ((record false φ).meet (record true ψ))) :=
  Proofs.joined φ ψ

/-- Combine the same two premises by separating projections automatically. -/
theorem projected (φ ψ : Fx) :
    D (.eqLab out (loop false) (loop true) ((record false φ).meet (record true ψ))) :=
  Proofs.projected φ ψ

/-- From the disputed entry the open round can jump back without any change. -/
theorem back (i : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.ExitsTo ((step i).den () (.inl x)) w (Res.mk ∅ (.inr (.inl x), w)) :=
  Proofs.back i x w

/-- Both exits from the disputed entry are possible on the very same heap. -/
theorem jump (i a : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.ExitsTo ((step i).den () (.inl x)) w
      (Res.mk ∅ (.inr (.inr (if a then .inr x else .inl x)), w)) :=
  Proofs.jump i a x w

/-- A complete run can return the key with the initial heap. -/
theorem returns (i : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.ExitsTo ((loop i).den () (.inl x)) w (Res.mk ∅ (x, w)) :=
  Proofs.returns i x w

/-- From that same input there is also a divergent run. -/
theorem diverges (i : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.Diverges ((loop i).den () (.inl x)) w :=
  Proofs.diverges i x w

/-- At either original record, the open rounds disagree on an admitted exit tag. -/
theorem rounds_differ (i : Bool) (φ : Fx) :
    ¬ AgreeLab (step false) (step true) (record i φ) :=
  Proofs.rounds_differ i φ

/-- The union as a whole admits no observable split. -/
theorem no_cover (φ ψ : Fx) :
    ¬ BaseRecordEquality.Covered (record false φ) (record true ψ) :=
  Proofs.no_cover φ ψ

/-- Any rewrite preserving framed agreement even just on the zero
record defeats finite propagation, with all fourteen typed heap schemas. -/
theorem no_finite (i : Bool) (φ ψ : Fx) (K : LTyR I [] Key) (B : LTyR I [] State)
    {r : RTm I [] (.prod Key State) (.lab State)}
    (e : AgreeLab (step i) r (record false φ)) :
    ¬ Reach (baseSpecs ℕ) (effects ℕ) K r B (record false φ) (record true ψ)
      ((record false φ).meet (record true ψ)) :=
  Proofs.no_finite i φ ψ K B e

/-- Projection gives the exact single-arrow meet with the typed heap table. -/
theorem one_cell (φ ψ : Fx) :
    Der (baseSpecs ℕ) (effects ℕ) (.eqLab out (.fst (loop false)) (.fst (loop true))
      (.arr Loc ((RecordBasis.Example.cell 0).or (RecordBasis.Example.cell 1)) (φ.both ψ))) :=
  HandlerChains.extend (baseSpecs ℕ) (joined φ ψ).congFst

/-- Agreement of complete loops at one projection does not force
agreement of their rounds there, even for an inhabited reduced union. -/
theorem no_opening (P : Assn I [Loc]) (φ : Fx) {x : ℕ} (ok : (P.sat ((), x)).Nonempty) :
    D (.eqLab out (.fst (.snd (loop false))) (.fst (.snd (loop true))) (.arr Loc P φ)) ∧
      ¬ AgreeLab (.fst (.snd (step false))) (.fst (.snd (step true))) (.arr Loc P φ) :=
  Proofs.no_opening P φ ok

end SSA.FeedbackMeet.Overlap
