module

public import Silmaril.Logic.Lem.Recursion.Ranked.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Ranked.Group

/-! # Existence, the source equation and uniqueness for ranked calls -/

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Arms
open Core
variable {n : Nat} {F : Fragment} {a c b : Ty n} {I : TypeModel}
  (e : Arms F a c b) (M : Model F) (δ : TyEnv n)

theorem Rank.checked (r : e.Rank M δ) : e.group.Decreases M r.order.rel :=
  Proofs.decreases e M δ r

theorem solves_iff (f : Table (sig a c b) δ Id) :
    e.group.Solves M f ↔ e.Equation M δ (fun x => f ⟨0, x⟩) :=
  Proofs.solves_iff e M δ f

/-- All type assignments and accumulators. No rank is required for the equivalence. -/
theorem valid_iff (N : Model (F.sum (sig a c b).fragment)) :
    e.group.Valid N ↔ e.Equations N := by
  rw [Group.valid_iff]
  exact forall_congr' fun δ => e.solves_iff _ δ _

variable (r : ∀ δ, e.Rank M δ)

include r in
theorem total : ∀ δ, e.group.Total M δ :=
  fun δ => e.group.total_of_decreases M δ (r δ).order.wf (r δ).checked

@[expose] def expand : Model (F.sum (sig a c b).fragment) :=
  e.group.extendWF M (fun δ => (r δ).order) (fun δ => (r δ).checked)

theorem equations : e.Equations (e.expand M r) :=
  (e.valid_iff _).mp (e.group.extendWF_valid M _ _)

/-- Over these imports the original curried equation determines the
whole new table, including its values on nonempty accumulators. -/
theorem unique (N : Model (F.sum (sig a c b).fragment)) (old : N.reduct Hom.left = M)
    (ok : e.Equations N) : N = e.expand M r :=
  (e.group.extend_unique N M (e.total M r) old ((e.valid_iff N).mpr ok)).trans
    (e.group.extendWF_eq M _ _ _).symm

end Silmaril.Logic.Lem.Recursion.Ranked.Arms
