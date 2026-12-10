module

import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Kernel replay of the actual fold signature with an arbitrary totalization -/

namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration
open scoped Shallow

private abbrev D := (TypeModel.unit.bind mapHead mapMeaning).bind Sugar.Sets.head Sugar.Sets.meaning
private theorem h : Carriers D := ⟨rfl, rfl⟩

-- library/set_helpers.lem at the pinned revision (NOTICES/Lem/LICENSE).
private def spec := lem_files% ["set_helpers.lem" =>
  "val fold : forall 'a 'b. ('a -> 'b -> 'b) -> set 'a -> 'b -> 'b
declare hol      target_rep function fold = `ITSET`
declare isabelle target_rep function fold f A q = `Finite_Set.fold` f q A",
  "client.lem" => "include import Set_helpers"]

private def seed (t : Surface.Target) : Rules := {target := t, builtins := [Sugar.Sets.head]}
private def rest (t : Surface.Target) := (seed t).union (Classes.Adapter.rules t) rfl
private def policy (t : Surface.Target) (lib : Supply D) := (rules lib t).union (rest t) rfl
private def shared (t : Surface.Target) (lib : Supply D) : Hooks (some (policy t lib)) D :=
  let types : Elaboration.Adapter (seed t) D := fun _ _ => {}
  let a := types.combine (Classes.Adapter.adapter t D) rfl
  (over lib a (Component.right (a := seed t) (b := Classes.Adapter.rules t) rfl)).hooks

private def residual (off : Op.fold.Value D) : Supply D
  | .fold => some off
  | _ => none

private noncomputable def lib (t : Surface.Target) (off : Op.fold.Value D) :=
  h.mathematical t none (residual off)

private noncomputable def linked (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) (off : Op.fold.Value D) :=
  spec.link (policy t (lib t off)) D (shared t (lib t off)) (by rcases ok with rfl | rfl <;> lem_rfl)

private noncomputable def exported (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) (off : Op.fold.Value D) :=
  (Shallow.value? (linked t ok off).development ["Client", "fold"] Op.fold.profile.lower).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

private theorem importedFold (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (off : Op.fold.Value D) (δ : TyEnv 2) : (exported t ok off).apply δ = h.fold off δ := by
  rcases ok with rfl | rfl <;> lem_rfl

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) (off : Op.fold.Value D)
    (δ : TyEnv 2) (f : (δ 0).carrier → (δ 1).carrier → (δ 1).carrier) [LeftCommutative f]
    (s : @Val 2 D δ (set (.param 0))) (z : (δ 1).carrier) (xs : List (δ 0).carrier)
    (enum : Sets.Enumerates (h.elts δ (.param 0) s) xs) :
    (exported t ok off).apply δ f s z = xs.foldr f z := by
  erw [importedFold]
  exact Sets.folds_unique f (h.fold_spec off δ f s (Sets.enumerates_iff.mp ⟨xs, enum⟩) z) ⟨xs, enum, rfl⟩

end Silmaril.Logic.Lem.Library.Collections
