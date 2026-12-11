module

public import Silmaril.Logic.Lem.ToHOL.Shared.Instances
import Silmaril.Proofs.Logic.Lem.ToHOL.Shared.Instances

/-! # A common assignment covers all the original parameter vectors -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToHOL.Shared
open Core

variable {F : Fragment} {m n : Nat} (x : Row F n) (M : Interpretation F)

theorem Row.at_instantiate (δ : TyEnv m) (σ : Fin n → Ty m) :
    letI := M.types
    (x.instantiate σ).At M δ ↔ x.At M (fun i => (σ i).denote δ) :=
  Proofs.at_instantiate M δ σ x

/-- A requested instance follows from the schema. No converse is needed. -/
theorem Row.instance_of_holds (σ : Fin n → Ty m) (h : family.holds M x.source) :
    family.holds M (x.instantiate σ).source :=
  ((x.instantiate σ).holds_iff M).mpr (fun δ => (x.at_instantiate M δ σ).mpr ((x.holds_iff M).mp h _))

namespace Schema

variable (xs : List (Entry F)) (i : {i // i ∈ xs})

theorem at_iff (δ : TyEnv (width xs)) :
    (row xs i).At M δ ↔ i.val.2.At M (δ ∘ Fin.castLE (bound xs i)) :=
  i.val.2.at_instantiate M δ _

/-- The common vector ranges over all small pointed assignments,
including different points on the same carrier. -/
theorem all_iff : (∀ δ, (row xs i).At M δ) ↔ family.holds M i.val.2.source := by
  have : Nonempty HOL.Pointed := ⟨⟨Bool, false⟩⟩
  exact (forall_congr' (at_iff M xs i)).trans
    ((Fin.castLE_injective (bound xs i)).surjective_comp_right.forall.symm.trans (i.val.2.holds_iff M).symm)

variable [DecidableEq (Ref F (width xs))]
universe u

/-- A separately supplied model needs only the carrier and constant
checks of Representation. Its carriers can live in a larger universe. -/
theorem at_model {δ : TyEnv (width xs)} {N : HOLLight.Model.{u} (layout xs).sig}
    (R : Representation (binding xs) M.terms δ N) :
    (Institution.Metatheory.HOL.room (layout xs).sign).Sat (.mk N) (sequent xs i) ↔
      i.val.2.At M (δ ∘ Fin.castLE (bound xs i)) :=
  (Batch.sat_iff (row xs) R i).trans (at_iff M xs i δ)

/-- Across all assignments, a family representing the same table
satisfies the shared sequent exactly when the source row holds. -/
theorem represented_iff (N : TyEnv (width xs) → HOLLight.Model.{u} (layout xs).sig)
    (R : ∀ δ, Representation (binding xs) M.terms δ (N δ)) :
    (∀ δ, (Institution.Metatheory.HOL.room (layout xs).sign).Sat (.mk (N δ)) (sequent xs i)) ↔
      family.holds M i.val.2.source :=
  (forall_congr' (fun δ => Batch.sat_iff (row xs) (R δ) i)).trans (all_iff M xs i)

theorem holds_iff :
    family.holds M (assertion xs i) ↔ family.holds M i.val.2.source :=
  represented_iff M xs i _ ((binding xs).representation M.terms)

end Schema
end Silmaril.Logic.Lem.ToHOL.Shared
