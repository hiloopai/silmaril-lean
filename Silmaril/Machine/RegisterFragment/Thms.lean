module

public import Silmaril.Machine.RegisterFragment.Defs
import Silmaril.Proofs.Machine.RegisterFragment.Basic

/-!
# Laws of register-only fragments

* **Untouched rest.** `Frag.Hom.untouched_sem`: along an arrow `X ⟶ Y`, every outcome of every
  instruction of `Y` keeps the part of `Y`'s state outside the frame of `X`.
* **Total inclusion is fully faithful.** The `Full` and `Faithful` instances of `Frag.toOp`,
  from `Frag.toOpFullyFaithful` (`RegisterFragment/Defs`).
* **Support restriction is left adjoint to total inclusion.** `OpFrag.supportAdjunction :
  OpFrag.support ⊣ Frag.toOp` is in `RegisterFragment/Defs`: an arrow from the supported part
  of `X` to a total `Y` is an opcode-partial arrow `X ⟶ toOp Y`, whose target-defined opcodes
  (all of them) have matching source definitions. `OpFrag.supportHomEquiv_reindex` here.
* **Change of outcome kind.** `Frag.mapEffect η` is faithful (`Frag.mapEffect_faithful`) and full
  when the components of `η` are injective (`Frag.mapEffect_full`). Every edge of
  `RegisterFragment/Defs` is injective (`EffectMap.idOption_injective`, …), so each is fully
  faithful.

Not an edge: `UB → Set` sending `.ub` to every state is not natural, and `Option → UB` sending
no successor to UB would conflate the two; neither is given.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

/-- Along an arrow `X ⟶ Y`, every outcome of an instruction of `Y` keeps the untouched part of
`Y`'s state. -/
theorem Frag.Hom.untouched_sem {X Y : Frag M} (f : X ⟶ Y) (j : Y.Inst) (s : Y.State) :
    f.frame.untouched <$> Y.sem j s =
      (fun _ => f.frame.untouched s) <$> X.sem (f.reindex j) (f.frame.get s) := by
  rw [f.sem_eq j]
  exact RegisterFrame.untouched_liftM _ _ _

/-! ## Total inclusion and support restriction -/

instance : (Frag.toOp (M := M)).Full := Frag.toOpFullyFaithful.full
instance : (Frag.toOp (M := M)).Faithful := Frag.toOpFullyFaithful.faithful

@[simp] theorem OpFrag.supportHomEquiv_reindex {X : OpFrag M} {Y : Frag M}
    (g : OpFrag.support.obj X ⟶ Y) (j : Y.Inst) :
    (OpFrag.supportHomEquiv X Y g).reindex j = (g.reindex j).1 := rfl

/-! ## Change of outcome kind -/

variable {N : Type u → Type u} [Functor N] [LawfulFunctor N]

instance Frag.mapEffect_faithful (η : EffectMap M N) : (Frag.mapEffect η).Faithful where
  map_injective h := by
    have hr := congrArg Frag.Hom.reindex h
    have hf := congrArg Frag.Hom.frame h
    exact Frag.hom_ext hr hf

/-- Change of outcome kind is full when `η` is injective. -/
theorem Frag.mapEffect_full (η : EffectMap M N)
    (hη : ∀ {α : Type u}, Function.Injective (η.app (α := α))) : (Frag.mapEffect η).Full :=
  Proofs.Machine.RegisterFragment.mapEffect_full η @hη

theorem EffectMap.idOption_injective {α : Type u} :
    Function.Injective (EffectMap.idOption.app (α := α)) := Option.some_injective _

theorem EffectMap.idUB_injective {α : Type u} :
    Function.Injective (EffectMap.idUB.app (α := α)) := UB.ok_injective

theorem EffectMap.idSet_injective {α : Type u} :
    Function.Injective (EffectMap.idSet.app (α := α)) := Set.singleton_injective

theorem EffectMap.optionSet_injective {α : Type u} :
    Function.Injective (EffectMap.optionSet.app (α := α)) :=
  Proofs.Machine.RegisterFragment.optionSet_injective

theorem EffectMap.ubSetUB_injective {α : Type u} :
    Function.Injective (EffectMap.ubSetUB.app (α := α)) := Set.singleton_injective

theorem EffectMap.setSetUB_injective {α : Type u} :
    Function.Injective (EffectMap.setSetUB.app (α := α)) :=
  Set.image_injective.mpr UB.ok_injective

end Silmaril.Machine.RegisterFragment
