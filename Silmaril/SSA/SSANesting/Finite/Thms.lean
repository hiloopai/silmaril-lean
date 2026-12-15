module

public import Silmaril.SSA.SSANesting.Finite.Defs
import Silmaril.Proofs.SSA.SSANesting.Finite.Check

/-! Finite nesting and liveness checks for Neel Krishnaswami’s ordinary SSA. -/

public section

namespace SSA.Ord.Flow

variable {B X Y : Type} [Fintype B] [DecidableEq B]

variable {F : Flow B X Y}
  [∀ n x, Decidable (x ∈ F.use n)] [∀ n x, Decidable (x ∈ F.bound n)]
  [∀ n y, Decidable (y ∈ F.jump n)]

/-- Exact live-in computation for one variable, including at main. -/
theorem mem_liveBlocks (x : X) (n : Option B) : n ∈ F.liveBlocks x ↔ x ∈ F.live n :=
  Proofs.mem_liveBlocks x n

variable [Fintype X]

theorem mem_directBlocks (p n : Option B) : n ∈ F.directBlocks p ↔ F.DirectNest p n :=
  Proofs.mem_directBlocks p n

/-- The finite closure computes nonempty nesting, including self-nesting. -/
theorem mem_nestedBlocks (p n : Option B) : n ∈ F.nestedBlocks p ↔ F.Nests p n :=
  Proofs.mem_nestedBlocks p n

/-- With complete enumeration the search returns the unique canonical parent. -/
theorem findNestParent_eq (blocks : List B) (hall : ∀ b, b ∈ blocks)
    (b : B) (hr : F.Reach (some b)) (he : F.live none ⊆ F.inp) :
    F.findNestParent blocks b = some (F.nestingTree b) :=
  Proofs.findNestParent_eq blocks hall b hr he

variable [Fintype Y] [DecidableEq Y]
  [∀ x, Decidable (x ∈ F.inp)] [∀ y, Decidable (y ∈ F.exit)]

/-- The check also rejects interfaces that assume their own definitions. -/
theorem checkNesting_iff : F.checkNesting = true ↔ F.UseFresh ∧ F.Nesting :=
  Proofs.checkNesting_iff

/-- On reachable programs the test decides the existence of a dominance derivation. -/
theorem checkNesting_iff_derives (hr : ∀ b, F.Reach (some b)) :
    F.checkNesting = true ↔ ∃ D, F.Derives D :=
  Proofs.checkNesting_iff_derives hr

end SSA.Ord.Flow
