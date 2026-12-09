module

public import Silmaril.Machine.RegisterFragment.Control.Defs
public import Silmaril.Machine.RegisterFragment.Thms
public import Mathlib.CategoryTheory.EqToHom
import Silmaril.Proofs.Machine.RegisterFragment.Control

/-!
# Forgetting and reifying addresses

* `CFrag.forget` and `CFragIso.reify` are functors (`Control/Defs`); `CFragIso.reify_map_frame`
  records the frame of a reified arrow: registers through the frame, the address through the
  inverse equivalence.
* `CFrag.Hom.reifySim`: an arrow `f : X ⟶ Y` with an **arbitrary** address map gives a
  simulation of `reifyObj Y` by `reifyObj X`, relating the address registers by `f.addr`. No
  frame of `reifyObj` exists in general, because the address map need not be invertible.
* `CFrag.Hom.reifyRel_total_iff`: that relation covers every concrete state exactly when
  `f.addr` is surjective, so for a non-surjective map the comparison is lax (range only).
* `CFrag.mapEffect_map_addr` and friends: change of outcome kind keeps arrows' data.
* `CFrag.mapEffect_comp_forget`: changing the outcome kind commutes with forgetting the
  address, `CFrag.mapEffect η ⋙ CFrag.forget = CFrag.forget ⋙ Frag.mapEffect η`. Objects agree
  by naturality of `η` (`CFrag.forget_mapEffect_obj`, not by `rfl`), arrows keep their data.
* `CFrag.reify_sim_forget`, `CFrag.forget_sim_reify`: a reified fragment and its forgetful
  image simulate each other along the projection to registers.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

theorem CFragIso.reify_map_frame {X Y : CFragIso M} (f : X ⟶ Y) :
    (CFragIso.reify.map f).frame = CFragIso.reifyFrame f.frame f.addr := rfl

/-- An arbitrary address map gives a simulation between the reified fragments. -/
theorem CFrag.Hom.reifySim (L : Relator M) {X Y : CFrag M} (f : X ⟶ Y) :
    Sim L (CFrag.reifyObj Y) (CFrag.reifyObj X) (fun j i => f.reindex j = i)
      (fun p q => f.frame.get p.1 = q.1 ∧ p.2 = f.addr q.2) :=
  Proofs.Machine.RegisterFragment.Control.reifySim L f

/-- The relation of `CFrag.Hom.reifySim` relates every concrete reified state exactly when the
address map is surjective: outside its range the simulation says nothing. -/
theorem CFrag.Hom.reifyRel_total_iff {X Y : CFrag M} (f : X ⟶ Y) [Nonempty Y.State] :
    (∀ p : Y.State × Y.Addr, ∃ q : X.State × X.Addr,
      f.frame.get p.1 = q.1 ∧ p.2 = f.addr q.2) ↔ Function.Surjective f.addr :=
  Proofs.Machine.RegisterFragment.Control.reifyRel_total_iff f

omit [LawfulFunctor M] in
theorem CFrag.reify_sim_forget (L : Relator M) (X : CFrag M) :
    Sim L (CFrag.reifyObj X) (CFrag.forgetObj X) Eq (fun p s => p.1 = s) :=
  Proofs.Machine.RegisterFragment.Control.reify_sim_forget L X

omit [LawfulFunctor M] in
theorem CFrag.forget_sim_reify (L : Relator M) (X : CFrag M) :
    Sim L (CFrag.forgetObj X) (CFrag.reifyObj X) Eq (fun s p => s = p.1) :=
  Proofs.Machine.RegisterFragment.Control.forget_sim_reify L X

@[simp] theorem CFrag.mapEffect_map_addr {N : Type u → Type u} [Functor N] [LawfulFunctor N]
    (η : EffectMap M N) {X Y : CFrag M} (f : X ⟶ Y) :
    ((CFrag.mapEffect η).map f).addr = f.addr := rfl

@[simp] theorem CFrag.mapEffect_map_reindex {N : Type u → Type u} [Functor N] [LawfulFunctor N]
    (η : EffectMap M N) {X Y : CFrag M} (f : X ⟶ Y) :
    ((CFrag.mapEffect η).map f).reindex = f.reindex := rfl

/-- Forgetting the address after a change of kind is the change of kind of the forgotten
fragment, by naturality of `η` at `Prod.fst`. -/
theorem CFrag.forget_mapEffect_obj {N : Type u → Type u} [Functor N] [LawfulFunctor N]
    (η : EffectMap M N) (X : CFrag M) :
    CFrag.forget.obj ((CFrag.mapEffect η).obj X) = (Frag.mapEffect η).obj (CFrag.forget.obj X) :=
  congrArg (Frag.mk X.Inst X.State) (funext fun _ => funext fun _ => (η.naturality _ _).symm)

/-- **Change of kind commutes with forgetting the address.** -/
theorem CFrag.mapEffect_comp_forget {N : Type u → Type u} [Functor N] [LawfulFunctor N]
    (η : EffectMap M N) : CFrag.mapEffect η ⋙ CFrag.forget = CFrag.forget ⋙ Frag.mapEffect η :=
  Functor.hext (CFrag.forget_mapEffect_obj η) fun X Y _ =>
    Frag.Hom.hext (CFrag.forget_mapEffect_obj η X) (CFrag.forget_mapEffect_obj η Y) _ _ .rfl .rfl

end Silmaril.Machine.RegisterFragment
