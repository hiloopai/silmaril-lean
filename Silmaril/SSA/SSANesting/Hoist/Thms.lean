module

public import Silmaril.SSA.SSANesting.Hoist.Defs
import Silmaril.Proofs.SSA.SSANesting.Hoist.Normalize

/-! Hoisting to the nesting tree in Neel Krishnaswami’s ordinary SSA (§4.3, H1). -/

public section

namespace SSA.Ord.Flow

variable {B X Y : Type} {F : Flow B X Y} {D T : B → Option B} {b c : B} {p n : Option B}

/-- The inverse is exactly Krishnaswami's sink, including its jump condition. -/
theorem hoist_inverse (h : F.IsDer D) (hc : (F.movable D b).Nonempty) :
    F.IsSink (F.hoistAt D b) D (D b) b (F.movable D b) :=
  Proofs.hoist_inverse h hc

/-- (H1) No node of a moved subtree needs b's bindings or a child that stays behind. -/
theorem hoist_safe (h : F.IsDer D) (hc : c ∈ F.movable D b)
    (ha : Anc D (some c) n) (hr : F.Reach n) :
    ¬ F.Nests (some b) n ∧ (∀ x ∈ F.bound (some b), x ∉ F.live n) ∧
      ∀ i, D i = some b → i ∉ F.movable D b → ¬ F.edge n i :=
  Proofs.hoist_safe h hc ha hr

/-- Every step preserves the premises of dom. -/
theorem hoist_isDer (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D) (ht : F.Hoist D T) :
    F.IsDer T :=
  Proofs.hoist_isDer hr h ht

/-- (H1) A tree is in normal form exactly when every non-main parent nests its child. -/
theorem hoist_normal_iff (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D) :
    (¬ ∃ T, F.Hoist D T) ↔ D = F.nestingTree :=
  Proofs.hoist_normal_iff hr h

/-- (H1) Every nonempty hoist strictly decreases the sum of depths. -/
theorem hoist_decreases [Finite B] (hr : ∀ i, F.Reach (some i))
    (h : F.IsDer D) (ht : F.Hoist D T) : depthSum T < depthSum D :=
  Proofs.hoist_decreases hr h ht

/-- (H1) Every derivation reaches the nesting tree by finitely many prescribed hoists. -/
theorem hoist_nestingTree [Finite B] (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D) :
    Relation.ReflTransGen F.Hoist D F.nestingTree :=
  Proofs.hoist_nestingTree hr h

/-- Reverse a hoist sequence so the existing (H2) proof applies step by step. -/
theorem sinks_of_hoists (hr : ∀ i, F.Reach (some i)) (h : F.IsDer D)
    (ht : Relation.ReflTransGen F.Hoist D T) : Relation.ReflTransGen F.Sink T D :=
  Proofs.sinks_of_hoists hr h ht

end SSA.Ord.Flow
