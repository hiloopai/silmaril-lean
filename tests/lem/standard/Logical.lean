module

public import Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
import tests.lem.library.numbers.Logical

/-! # Interpreter-only mathematical profile for Standard corpus checks

The extern names below have no runtime implementations. Linkers can
inspect availability and store partially applied operators. Do not run
claims or force noncomputable operations with this profile.
-/

namespace Silmaril.Logic.Lem.Tests.Standard
open Core Library Library.Collections
open Silmaril.Logic.Lem.Standard
open Indreln.Source.Adapter (Results)

@[extern "lem_test_no_description_evaluator"]
private def describe (α : Type) (p : α → Bool) : Option α := Structural.Description.unique p

private def description : Structural.Description.Operator := ⟨describe, rfl⟩

private abbrev choices (t : Surface.Target) (D : TypeModel) :=
  partialChoices t (collectionDefaults D)

variable (t : Surface.Target) {D : TypeModel} (h : Carriers D) (r : Option (Results D))

@[extern "lem_test_no_collection_evaluator"]
private def operation (o : Op) (ok : (h.mathematical t r (choices t D) o).isSome)
    (δ : TyEnv o.profile.plain.arity) : @Val _ D δ o.profile.plain.body :=
  (h.mathematical t r (choices t D) o).get ok δ

/-- Compute only the dependency check. The proof recovers the actual
mathematical value at the declared scheme, including for partial operations. -/
private def slot (o : Op) :
    {v : Option (o.Value D) // v = h.mathematical t r (choices t D) o} :=
  let enabled := match o.needs t with
    | .internal => true
    | .maybeCodec => r.isSome
    | .offDomain | .foreign => (choices t D o).isSome
  have available : (h.mathematical t r (choices t D) o).isSome = enabled :=
    h.available t r o (choices t D)
  if yes : enabled then
    ⟨some (operation t h r o (available.trans yes)), Option.some_get (available.trans yes)⟩
  else
    ⟨none, (Option.not_isSome_iff_eq_none.mp fun ok => yes (available.symm.trans ok)).symm⟩

private def collections : CollectionModel t :=
  ⟨collectionDefaults, fun _ c codec =>
    ⟨fun o => (slot t c codec o).val, funext fun o => (slot t c codec o).property⟩⟩

public def mathematical : Profile t where
  predicates? := some Tests.Numbers.predicates
  reals? := some (Tests.Numbers.reals t)
  description? := some description
  collections? := some (collections t)

public theorem mathematical_eq : mathematical t = Silmaril.Logic.Lem.Standard.mathematical t := by
  unfold mathematical
  rw [Tests.Numbers.predicates_eq, Tests.Numbers.reals_eq, description.eq_full, (collections t).eq_full]
  rfl

end Silmaril.Logic.Lem.Tests.Standard
