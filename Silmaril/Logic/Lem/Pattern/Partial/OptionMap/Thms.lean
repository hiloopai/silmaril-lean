module

public import Silmaril.Logic.Lem.Pattern.Partial.OptionMap.Defs
public import Silmaril.Logic.Lem.Pattern.Partial.Image
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.OptionMap

/-! # The linked comprehension and its finite insertion interpretation -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.OptionMap
open Core

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) (δ : TyEnv 2)
  (f : (δ 1).carrier → Option (δ 0).carrier) (xs : (δ 1).carrier → Bool)

/-- In the full predicate model there is no finiteness condition. The
bijection `repr` ranges over all values of the allocated Maybe type. -/
theorem mem (y : (δ 0).carrier) :
    setOptionMap t ok δ f xs y = true ↔ ∃ x, xs x = true ∧ f x = some y :=
  Proofs.mem δ t ok f xs y

/-- Arbitrary completions give the same guarded image, even on infinite inputs. -/
theorem image_eq (proj : (δ 1).carrier → (δ 0).carrier)
    (hits : ∀ x, xs x = true → ∀ y, f x = some y → proj x = y) :
    proj '' {x | xs x = true ∧ (f x).isSome} = {y | setOptionMap t ok δ f xs y = true} :=
  Proofs.image_eq δ t ok f xs proj hits

/-- An explicit enumeration suffices for a fold comparison. Even
input-dependent completions agree when they select every visited payload. -/
theorem fold_eq (vs : List (δ 1).carrier) (enumerates : ∀ x, x ∈ vs ↔ xs x = true)
    (proj : (δ 1).carrier → (δ 0).carrier) (hits : ∀ x ∈ vs, ∀ y, f x = some y → proj x = y) :
    vs.foldl (fun s x => if (f x).isSome then insert (proj x) s else s) (∅ : Set (δ 0).carrier) =
      {y | setOptionMap t ok δ f xs y = true} := by
  ext y
  simp only [optionFold vs f proj hits, Set.mem_empty_iff_false, false_or, enumerates, Set.mem_ofPred_eq, mem]

end Silmaril.Logic.Lem.Pattern.Partial.OptionMap
