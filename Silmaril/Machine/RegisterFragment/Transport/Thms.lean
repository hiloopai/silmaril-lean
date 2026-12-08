module

public import Silmaril.Machine.RegisterFragment.Transport.Defs
import Silmaril.Proofs.Machine.RegisterFragment.Transport

/-!
# Relational transport: laws, relators along effect embeddings, and the embedding diamond

## Structure to simulation

* `SimCat L` is a category (`Transport/Defs`); `SimCat.transport L : (Frag M)ᵒᵖ ⥤ SimCat L`
  and `SimCat.transportRev L : Frag M ⥤ SimCat L` are functors.
* `Frag.Hom.toSim_eq_toSim_iff`: the transport of `f` keeps exactly `f.reindex` and
  `f.frame.get`. `SimCat.transport_not_faithful`: two arrows that differ only in how the frame
  writes back (`put`) have the same transport, so simulation forgets framing.

## Relators along effect embeddings

`EffectMap.Preserves` and `EffectMap.Reflects` hold for identities and compose. For the edges of
`RegisterFragment/Defs`, with the relator of each kind (`Relator.id`, `.option`, `.ub`, `.set`,
`.comp .set .ub`):

| Edge | Preserves | Reflects |
| --- | --- | --- |
| `idOption` | yes | yes |
| `idUB` | yes | yes |
| `idSet` | yes | yes |
| `optionSet` | yes | **no** (`EffectMap.optionSet_not_reflects`) |
| `ubSetUB` | yes | yes |
| `setSetUB` | yes | yes |

So `SimCat.mapEffect η` is faithful, and full for every edge but `optionSet`
(`SimCat.mapEffect_full`). It commutes with transport on the nose
(`SimCat.transport_comp_mapEffect`).

## The embedding diamond

`EffectMap.idUB_comp_ubSetUB`: the two embeddings `Id → UB → Set ∘ UB` and
`Id → Set → Set ∘ UB` are equal (both send `x` to `{ok x}`), hence so are the induced functors
on fragments (`Frag.mapEffect_diamond`) and on simulations (`SimCat.mapEffect_diamond`).
`EffectMap.idOption_comp_optionSet`: `Id → Option → Set` is `Id → Set`.

Blocked and UB stay apart: `Option → Set → Set ∘ UB` sends no successor to the empty set,
not to `{ub}` (`EffectMap.blocked_ne_ub`). No `UB → Set` edge is given; it is not natural.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

/-! ## Structure to simulation -/

/-- The transport of an arrow keeps exactly its reindexing and the registers it reads. -/
theorem Frag.Hom.toSim_eq_toSim_iff (L : Relator M) {X Y : Frag M} (f g : X ⟶ Y) :
    f.toSim L = g.toSim L ↔ f.reindex = g.reindex ∧ f.frame.get = g.frame.get :=
  Proofs.Machine.RegisterFragment.Transport.toSim_eq_toSim_iff L f g

/-- **Simulation forgets framing**: transport is not faithful. Two frames of `Bool × Bool`
around its first register read alike and write back differently. -/
theorem SimCat.transport_not_faithful :
    ¬ (SimCat.transport (M := Id.{0}) Relator.id).Faithful :=
  Proofs.Machine.RegisterFragment.Transport.transport_not_faithful

@[simp] theorem SimCat.transport_map_inst (L : Relator M) {X Y : (Frag M)ᵒᵖ} (f : X ⟶ Y) :
    ((SimCat.transport L).map f).inst = fun j i => f.unop.reindex j = i := rfl

@[simp] theorem SimCat.transport_map_state (L : Relator M) {X Y : (Frag M)ᵒᵖ} (f : X ⟶ Y) :
    ((SimCat.transport L).map f).state = fun s r => f.unop.frame.get s = r := rfl

/-! ## Relators along effect embeddings -/

variable {N : Type u → Type u} [Functor N] [LawfulFunctor N]
variable {P : Type u → Type u} [Functor P] [LawfulFunctor P]

omit [LawfulFunctor M] in
theorem EffectMap.Preserves.id (L : Relator M) : (EffectMap.id M).Preserves L L :=
  fun _ _ _ h => h

omit [LawfulFunctor M] in
theorem EffectMap.Reflects.id (L : Relator M) : (EffectMap.id M).Reflects L L :=
  fun _ _ _ h => h

omit [LawfulFunctor M] [LawfulFunctor N] [LawfulFunctor P] in
theorem EffectMap.Preserves.comp {η : EffectMap M N} {θ : EffectMap N P} {LM : Relator M}
    {LN : Relator N} {LP : Relator P} (hη : η.Preserves LM LN) (hθ : θ.Preserves LN LP) :
    (η.comp θ).Preserves LM LP :=
  fun R _ _ h => hθ R _ _ (hη R _ _ h)

omit [LawfulFunctor M] [LawfulFunctor N] [LawfulFunctor P] in
theorem EffectMap.Reflects.comp {η : EffectMap M N} {θ : EffectMap N P} {LM : Relator M}
    {LN : Relator N} {LP : Relator P} (hη : η.Reflects LM LN) (hθ : θ.Reflects LN LP) :
    (η.comp θ).Reflects LM LP :=
  fun R _ _ h => hη R _ _ (hθ R _ _ h)

/-- Change of kind on simulations commutes with transport, on the nose. -/
theorem SimCat.transport_comp_mapEffect (η : EffectMap M N) {LM : Relator M} {LN : Relator N}
    (hη : η.Preserves LM LN) :
    SimCat.transport LM ⋙ SimCat.mapEffect η hη = (Frag.mapEffect η).op ⋙ SimCat.transport LN :=
  rfl

/-- The same for the covariant transport. -/
theorem SimCat.transportRev_comp_mapEffect (η : EffectMap M N) {LM : Relator M}
    {LN : Relator N} (hη : η.Preserves LM LN) :
    SimCat.transportRev LM ⋙ SimCat.mapEffect η hη = Frag.mapEffect η ⋙ SimCat.transportRev LN :=
  rfl

theorem SimCat.mapEffect_id (L : Relator M) :
    SimCat.mapEffect (EffectMap.id M) (EffectMap.Preserves.id L) = 𝟭 (SimCat L) := rfl

theorem SimCat.mapEffect_comp {η : EffectMap M N} {θ : EffectMap N P} {LM : Relator M}
    {LN : Relator N} {LP : Relator P} (hη : η.Preserves LM LN) (hθ : θ.Preserves LN LP) :
    SimCat.mapEffect (η.comp θ) (hη.comp hθ) = SimCat.mapEffect η hη ⋙ SimCat.mapEffect θ hθ :=
  rfl

/-- `SimCat.mapEffect` depends only on the effect map. -/
theorem SimCat.mapEffect_congr {η θ : EffectMap M N} {LM : Relator M} {LN : Relator N}
    (h : η = θ) (hη : η.Preserves LM LN) (hθ : θ.Preserves LM LN) :
    SimCat.mapEffect η hη = SimCat.mapEffect θ hθ := by
  subst h; rfl

instance SimCat.mapEffect_faithful (η : EffectMap M N) {LM : Relator M} {LN : Relator N}
    (hη : η.Preserves LM LN) : (SimCat.mapEffect η hη).Faithful where
  map_injective {_ _} a b h := by
    have hi := congrArg SimHom.inst h
    have hs := congrArg SimHom.state h
    exact SimCat.hom_ext (f := a) (g := b) hi hs

/-- A reflecting change of kind is full on simulations. -/
theorem SimCat.mapEffect_full (η : EffectMap M N) {LM : Relator M} {LN : Relator N}
    (hη : η.Preserves LM LN) (hr : η.Reflects LM LN) : (SimCat.mapEffect η hη).Full where
  map_surjective g := ⟨⟨g.inst, g.state, Sim.ofMapEffect hr g.sim⟩, rfl⟩

/-! ### The edges -/

theorem EffectMap.idOption_preserves : EffectMap.idOption.Preserves Relator.id Relator.option :=
  fun _ _ _ h => h

theorem EffectMap.idOption_reflects : EffectMap.idOption.Reflects Relator.id Relator.option :=
  fun _ _ _ h => h

theorem EffectMap.idUB_preserves : EffectMap.idUB.Preserves Relator.id Relator.ub :=
  fun _ _ _ h => h

theorem EffectMap.idUB_reflects : EffectMap.idUB.Reflects Relator.id Relator.ub :=
  fun _ _ _ h => h

theorem EffectMap.idSet_preserves : EffectMap.idSet.Preserves Relator.id Relator.set :=
  Proofs.Machine.RegisterFragment.Transport.idSet_preserves

theorem EffectMap.idSet_reflects : EffectMap.idSet.Reflects Relator.id Relator.set :=
  Proofs.Machine.RegisterFragment.Transport.idSet_reflects

theorem EffectMap.optionSet_preserves : EffectMap.optionSet.Preserves Relator.option Relator.set :=
  Proofs.Machine.RegisterFragment.Transport.optionSet_preserves

/-- **`Option → Set` does not reflect**: a blocked concrete step (no alternative) refines an
abstract successor under the forward simulation `Relator.set`, but not under `Relator.option`. -/
theorem EffectMap.optionSet_not_reflects :
    ¬ (EffectMap.optionSet.{u}).Reflects Relator.option Relator.set :=
  Proofs.Machine.RegisterFragment.Transport.optionSet_not_reflects

theorem EffectMap.ubSetUB_preserves :
    EffectMap.ubSetUB.Preserves Relator.ub (Relator.comp Relator.set Relator.ub) :=
  Proofs.Machine.RegisterFragment.Transport.ubSetUB_preserves

theorem EffectMap.ubSetUB_reflects :
    EffectMap.ubSetUB.Reflects Relator.ub (Relator.comp Relator.set Relator.ub) :=
  Proofs.Machine.RegisterFragment.Transport.ubSetUB_reflects

theorem EffectMap.setSetUB_preserves :
    EffectMap.setSetUB.Preserves Relator.set (Relator.comp Relator.set Relator.ub) :=
  Proofs.Machine.RegisterFragment.Transport.setSetUB_preserves

theorem EffectMap.setSetUB_reflects :
    EffectMap.setSetUB.Reflects Relator.set (Relator.comp Relator.set Relator.ub) :=
  Proofs.Machine.RegisterFragment.Transport.setSetUB_reflects

/-! ## The embedding diamond -/

omit [LawfulFunctor M] [LawfulFunctor N] in
/-- Effect maps are equal when their components are. -/
theorem EffectMap.ext {η θ : EffectMap M N} (h : ∀ {α : Type u} (x : M α), η.app x = θ.app x) :
    η = θ :=
  Proofs.Machine.RegisterFragment.Transport.effectMap_ext h

/-- **The diamond**: `Id → UB → Set ∘ UB` is `Id → Set → Set ∘ UB`. -/
theorem EffectMap.idUB_comp_ubSetUB :
    EffectMap.idUB.{u}.comp EffectMap.ubSetUB = EffectMap.idSet.comp EffectMap.setSetUB :=
  Proofs.Machine.RegisterFragment.Transport.idUB_comp_ubSetUB

/-- `Id → Option → Set` is `Id → Set`. -/
theorem EffectMap.idOption_comp_optionSet :
    EffectMap.idOption.{u}.comp EffectMap.optionSet = EffectMap.idSet :=
  Proofs.Machine.RegisterFragment.Transport.idOption_comp_optionSet

/-- The diamond on fragments. -/
theorem Frag.mapEffect_diamond :
    Frag.mapEffect EffectMap.idUB.{u} ⋙ Frag.mapEffect EffectMap.ubSetUB =
      Frag.mapEffect EffectMap.idSet ⋙ Frag.mapEffect EffectMap.setSetUB :=
  congrArg Frag.mapEffect EffectMap.idUB_comp_ubSetUB

/-- The diamond on simulations, with each kind's relator. -/
theorem SimCat.mapEffect_diamond :
    SimCat.mapEffect EffectMap.idUB.{u} EffectMap.idUB_preserves ⋙
        SimCat.mapEffect EffectMap.ubSetUB EffectMap.ubSetUB_preserves =
      SimCat.mapEffect EffectMap.idSet EffectMap.idSet_preserves ⋙
        SimCat.mapEffect EffectMap.setSetUB EffectMap.setSetUB_preserves :=
  SimCat.mapEffect_congr EffectMap.idUB_comp_ubSetUB
    (EffectMap.idUB_preserves.comp EffectMap.ubSetUB_preserves)
    (EffectMap.idSet_preserves.comp EffectMap.setSetUB_preserves)

/-- **Blocked is not UB**: `Option → Set → Set ∘ UB` sends no successor to no alternative, and
`UB → Set ∘ UB` sends UB to the single alternative UB. -/
theorem EffectMap.blocked_ne_ub {α : Type u} :
    (EffectMap.optionSet.comp EffectMap.setSetUB).app (none : Option α) ≠
      EffectMap.ubSetUB.app (UB.ub : UB α) :=
  Proofs.Machine.RegisterFragment.Transport.blocked_ne_ub

end Silmaril.Machine.RegisterFragment
