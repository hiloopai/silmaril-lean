module

public import Silmaril.SSA.SSANesting.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Sink.Thms

/-! Neel Krishnaswami's simultaneous hoist, *λ_SSA, ordinary SSA, and the label calculus*, §4.3. -/

@[expose] public section

namespace SSA.Ord.Flow

variable {B X Y : Type} (F : Flow B X Y) (D : B → Option B)

/-- All the children of b that b does not nest. Moving just one may break jump scope. -/
def movable (b : B) : Set B :=
  {c | D c = some b ∧ ¬ F.Nests (some b) (some c)}

/-- Move those children out one level. All other parent links are unchanged. -/
noncomputable def hoistAt (b c : B) : Option B :=
  letI := Classical.propDecidable
  if c ∈ F.movable D b then D b else D c

/-- One nonempty step of the hoisting procedure (H1). -/
def Hoist (T : B → Option B) : Prop :=
  ∃ b, (F.movable D b).Nonempty ∧ T = F.hoistAt D b

/-- Count one pair for each strict ancestor of each block, including main. -/
noncomputable def depthSum : Nat :=
  Set.ncard {p : Option B × B | SAnc D p.1 (some p.2)}

end SSA.Ord.Flow
