module

public import Silmaril.Machine.RegisterFragment.Defs

/-!
# Proofs: total inclusion, support restriction and change of outcome kind

The fullness of `Frag.mapEffect` and the injectivity of `EffectMap.optionSet`; restated in
`Silmaril/Machine/RegisterFragment/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterFragment

open CategoryTheory
open Silmaril.Machine
open Silmaril.Machine.RegisterFragment

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

theorem mapEffect_full {N : Type u → Type u} [Functor N] [LawfulFunctor N]
    (η : EffectMap M N) (hη : ∀ {α : Type u}, Function.Injective (η.app (α := α))) :
    (Frag.mapEffect η).Full where
  map_surjective {X Y} g := by
    refine ⟨⟨g.reindex, g.frame, fun j => funext fun s => hη ?_⟩, rfl⟩
    have h := congrFun (g.sem_eq j) s
    exact h.trans (η.naturality _ _).symm

theorem optionSet_injective {α : Type u} :
    Function.Injective (EffectMap.optionSet.app (α := α)) := by
  intro o o' h
  have key : ∀ a, o = some a ↔ o' = some a := fun a => Set.ext_iff.mp h a
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some b => exact absurd ((key b).mpr rfl) nofun
  | some a => exact ((key a).mp rfl).symm

end Silmaril.Proofs.Machine.RegisterFragment
