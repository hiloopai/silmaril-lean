module

public import Silmaril.SSA.SSAOrdinary.Defs
import Silmaril.Proofs.SSA.SSAOrdinary.Dominance

/-! # Deciding dominance and checking a reachable ordinary SSA interface -/

public section

namespace SSA.Ord.Flow

variable {B X Y : Type} {F : Flow B X Y}
  [Fintype B] [DecidableEq B] [∀ n y, Decidable (y ∈ F.jump n)]

theorem canReach_spec (t : Option B) (q : Option (Option B)) :
    F.canReach t q = true ↔ ∃ l, F.Path none t l ∧ ∀ p ∈ l, q ≠ some p :=
  DomProofs.canReach_spec t q

theorem canReach_iff (t : Option B) : F.canReach t none = true ↔ F.Reach t :=
  DomProofs.canReach_iff t

theorem dominates_iff (p t : Option B) : F.dominates p t = true ↔ F.Dom p t :=
  DomProofs.dominates_iff p t

theorem findIdom_iff (bs : List B) (all : ∀ b, b ∈ bs) (b : B) (p : Option B) :
    F.findIdom bs b = some p ↔ F.Reach (some b) ∧ F.IsIdom p b :=
  DomProofs.findIdom_iff bs all b p

end SSA.Ord.Flow

namespace SSA.Ord.Iface

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L}

/-- The search returns the unique immediate dominator on reachable labels. -/
theorem findIdom_iff (b : Lab P.N) (p : P.Node) :
    P.findIdom b = some p ↔ P.flow.Reach (some b) ∧ P.flow.IsIdom p b :=
  DomProofs.findIdom_iff b p

theorem hasIdom_iff (b : Lab P.N) :
    (∃ p, P.findIdom b = some p) ↔ P.flow.Reach (some b) := by
  simp only [findIdom_iff, exists_and_left]
  exact and_iff_left_of_imp Flow.exists_idom

/-- §3.5. No decision procedure for equality of primitive types is required.
A negative result may mean some block is unreachable. -/
theorem checkDominance_iff :
    P.checkDominance = true ↔ (∀ b, P.flow.Reach (some b)) ∧ ∃ D, P.Derives (fun _ => True) D :=
  DomProofs.checkDominance_iff

/-- Under the reachability premise, checking dominance or nesting agrees. -/
theorem checkDominance_eq_nesting (hr : ∀ b, P.flow.Reach (some b)) :
    P.checkDominance = P.checkNesting := by
  apply Bool.eq_iff_iff.mpr
  rw [checkDominance_iff, checkNesting_iff_derives hr, and_iff_right hr]

end SSA.Ord.Iface
