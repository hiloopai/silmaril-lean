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
* **Arrows have pull-back targets.** `Frag.Hom.eq_pull`: `Y = X.pull f.reindex f.frame`.
* **Change of outcome kind.** `Frag.mapEffect η` is faithful (`Frag.mapEffect_faithful`) and full
  when the components of `η` are injective (`Frag.mapEffect_full`). Every edge of
  `RegisterFragment/Defs` is injective (`EffectMap.idOption_injective`, …), so each is fully
  faithful. `Frag.mapEffect_id`, `Frag.mapEffect_comp` hold on the nose; on opcode-partial
  fragments only objectwise (`OpFrag.mapEffect_id_obj`, `OpFrag.mapEffect_comp_obj`), because
  `Option.map` must inspect each opcode. `Frag.toOp_comp_mapEffect`: inclusion commutes with
  change of kind on the nose (support restriction: `OpFrag.supportMapEffectNatIso` in `Defs`).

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

/-- Arrows between propositionally equal fragments are equal when their reindexing and frame
are. -/
theorem Frag.Hom.hext {X X' Y Y' : Frag M} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y)
    (g : X' ⟶ Y') (hr : f.reindex ≍ g.reindex) (hf : f.frame ≍ g.frame) : f ≍ g := by
  subst hX hY
  exact heq_of_eq (Frag.hom_ext (eq_of_heq hr) (eq_of_heq hf))

/-- Every arrow out of `X` lands in a pull-back of `X`. -/
theorem Frag.Hom.eq_pull {X Y : Frag M} (f : X ⟶ Y) : Y = X.pull f.reindex f.frame :=
  congrArg (Frag.mk Y.Inst Y.State) (funext f.sem_eq)

theorem Frag.mapEffect_id : Frag.mapEffect (EffectMap.id M) = 𝟭 (Frag M) := rfl

theorem Frag.mapEffect_comp {P : Type u → Type u} [Functor P] [LawfulFunctor P]
    (η : EffectMap M N) (θ : EffectMap N P) :
    Frag.mapEffect (η.comp θ) = Frag.mapEffect η ⋙ Frag.mapEffect θ := rfl

/-- On opcode-partial fragments the identity change of kind is the identity on objects (only
propositionally: `Option.map` must inspect each opcode), and arrows keep their data. -/
theorem OpFrag.mapEffect_id_obj (X : OpFrag M) :
    (OpFrag.mapEffect (EffectMap.id M)).obj X = X := by
  show OpFrag.mk X.Inst X.State _ = X
  congr
  funext i
  cases X.sem i <;> rfl

theorem OpFrag.mapEffect_comp_obj {P : Type u → Type u} [Functor P] [LawfulFunctor P]
    (η : EffectMap M N) (θ : EffectMap N P) (X : OpFrag M) :
    (OpFrag.mapEffect (η.comp θ)).obj X =
      (OpFrag.mapEffect θ).obj ((OpFrag.mapEffect η).obj X) := by
  show OpFrag.mk X.Inst X.State _ = OpFrag.mk X.Inst X.State _
  congr
  funext i
  exact (Option.map_map (fun g s => θ.app (g s)) (fun g s => η.app (g s)) (X.sem i)).symm

@[simp] theorem OpFrag.mapEffect_map_reindex (η : EffectMap M N) {X Y : OpFrag M} (f : X ⟶ Y) :
    ((OpFrag.mapEffect η).map f).reindex = f.reindex := rfl

@[simp] theorem OpFrag.mapEffect_map_frame (η : EffectMap M N) {X Y : OpFrag M} (f : X ⟶ Y) :
    ((OpFrag.mapEffect η).map f).frame = f.frame := rfl

@[simp] theorem Frag.mapEffect_map_reindex (η : EffectMap M N) {X Y : Frag M} (f : X ⟶ Y) :
    ((Frag.mapEffect η).map f).reindex = f.reindex := rfl

@[simp] theorem Frag.mapEffect_map_frame (η : EffectMap M N) {X Y : Frag M} (f : X ⟶ Y) :
    ((Frag.mapEffect η).map f).frame = f.frame := rfl

/-- Total inclusion commutes with change of outcome kind, on the nose. -/
theorem Frag.toOp_comp_mapEffect (η : EffectMap M N) :
    Frag.toOp ⋙ OpFrag.mapEffect η = Frag.mapEffect η ⋙ Frag.toOp := rfl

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
