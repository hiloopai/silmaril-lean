module

public import Silmaril.Machine.RegisterFragment.Sim.Thms
public import Mathlib.CategoryTheory.Opposites

/-!
# Relational transport: simulations as a category, and change of outcome kind

## Simulations, bundled

`SimHom L C A` is a simulation `Sim L C A P R` bundled with its instruction relation `P` and
state relation `R`. The proof is a proposition, so two bundled simulations are equal exactly when
their relations are (`SimHom.ext`; proof irrelevance). `SimCat L` is `Frag M` with these as
arrows: identities along `Eq`, composition along `Relation.Comp`. The category laws are the
laws of relational composition, so they hold by **relation extensionality** (`propext`,
`funext`), not on the nose.

## Structure to simulation

A framed reindexing `f : X ⟶ Y` makes `Y` concrete and `X` abstract: each instruction `j` of `Y`
runs `f.reindex j` of `X` on the registers `f.frame.get s` (`Frag.Hom.sim`). So the transport is
**contravariant**: `SimCat.transport L : (Frag M)ᵒᵖ ⥤ SimCat L`, along the graphs of `f.reindex`
and `f.frame.get`. The same arrow read backwards (`Frag.Hom.simRev`, along the converse graphs)
gives the covariant `SimCat.transportRev L : Frag M ⥤ SimCat L`.

Neither functor is faithful (`SimCat.transport_not_faithful` in `Transport/Thms`). A simulation
sees the registers read (`get`) but not how a frame writes them back (`put`), so it records
refinement and forgets framing. The untouched part of the state is a fact about the structural
arrow, `Frag.Hom.untouched_sem`, and not about its transport.

## Change of outcome kind against relators

`η : EffectMap M N` **preserves** relators `LM`, `LN` (`EffectMap.Preserves`) when it carries
`LM`-related outcomes to `LN`-related ones, and **reflects** them (`EffectMap.Reflects`) for the
converse. A preserving `η` lifts `Frag.mapEffect η` to `SimCat.mapEffect η : SimCat LM ⥤
SimCat LN`, keeping both relations. It commutes with transport on the nose
(`SimCat.transport_comp_mapEffect`). It is faithful, and full when `η` also reflects
(`Transport/Thms`).

Preservation and reflection of each edge of `RegisterFragment/Defs` are in `Transport/Thms`.
`Option → Set` preserves but does not reflect: the forward simulation `Relator.set` lets a
blocked (empty) concrete step refine any abstract step, and `Relator.option` does not.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

variable {M : Type u → Type u} [Functor M]

/-- A simulation of `C` by `A` along `L`, bundled with its relations. -/
@[ext]
structure SimHom (L : Relator M) (C A : Frag M) where
  /-- Related instructions, concrete to abstract. -/
  inst : C.Inst → A.Inst → Prop
  /-- Related states, concrete to abstract. -/
  state : C.State → A.State → Prop
  /-- The simulation. -/
  sim : Sim L C A inst state

/-- Fragments with simulations along `L` as arrows. -/
def SimCat (_L : Relator M) : Type (u + 1) := Frag M

namespace SimCat

variable {L : Relator M}

/-- A fragment as an object of `SimCat L`. -/
def of (L : Relator M) (X : Frag M) : SimCat L := X

/-- The fragment of an object of `SimCat L`. -/
def frag (X : SimCat L) : Frag M := X

instance : Category (SimCat L) where
  Hom C A := SimHom L C.frag A.frag
  id X := ⟨Eq, Eq, Sim.refl L X.frag⟩
  comp f g := ⟨Relation.Comp f.inst g.inst, Relation.Comp f.state g.state, Sim.comp f.sim g.sim⟩
  id_comp _ := SimHom.ext Relation.eq_comp Relation.eq_comp
  comp_id _ := SimHom.ext Relation.comp_eq Relation.comp_eq
  assoc _ _ _ := SimHom.ext Relation.comp_assoc Relation.comp_assoc

@[simp] theorem id_inst (X : SimCat L) : SimHom.inst (𝟙 X) = Eq := rfl
@[simp] theorem id_state (X : SimCat L) : SimHom.state (𝟙 X) = Eq := rfl
@[simp] theorem comp_inst {X Y Z : SimCat L} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SimHom.inst (f ≫ g) = Relation.Comp f.inst g.inst := rfl
@[simp] theorem comp_state {X Y Z : SimCat L} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SimHom.state (f ≫ g) = Relation.Comp f.state g.state := rfl

@[ext] theorem hom_ext {X Y : SimCat L} {f g : X ⟶ Y} (hi : f.inst = g.inst)
    (hs : f.state = g.state) : f = g := SimHom.ext hi hs

end SimCat

/-! ## Transport of framed reindexings -/

variable [LawfulFunctor M]

/-- A framed reindexing `X ⟶ Y` as a simulation of `Y` by `X` (`Frag.Hom.sim`). -/
def Frag.Hom.toSim (L : Relator M) {X Y : Frag M} (f : X ⟶ Y) : SimHom L Y X :=
  ⟨fun j i => f.reindex j = i, fun s r => f.frame.get s = r, f.sim L⟩

/-- A framed reindexing `X ⟶ Y` as a simulation of `X` by `Y` (`Frag.Hom.simRev`). -/
def Frag.Hom.toSimRev (L : Relator M) {X Y : Frag M} (f : X ⟶ Y) : SimHom L X Y :=
  ⟨fun i j => f.reindex j = i, fun r s => f.frame.get s = r, f.simRev L⟩

/-- The graph of a composite is the composite of the graphs. -/
theorem SimCat.graph_comp {α β γ : Type u} (g : γ → β) (f : β → α) :
    Relation.Comp (fun c b => g c = b) (fun b a => f b = a) = fun c a => f (g c) = a :=
  funext fun _ => funext fun _ => propext ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨_, rfl, h⟩⟩

/-- The converse graph of a composite is the composite of the converse graphs. -/
theorem SimCat.graph_comp_rev {α β γ : Type u} (f : β → α) (g : γ → β) :
    Relation.Comp (fun a b => f b = a) (fun b c => g c = b) = fun a c => f (g c) = a :=
  funext fun _ => funext fun _ => propext ⟨fun ⟨_, h, h'⟩ => h' ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- **Transport**: a framed reindexing `X ⟶ Y` is a simulation of the concrete `Y` by the
abstract `X`, contravariantly. -/
def SimCat.transport (L : Relator M) : (Frag M)ᵒᵖ ⥤ SimCat L where
  obj X := SimCat.of L X.unop
  map f := f.unop.toSim L
  map_id _ := rfl
  map_comp f g := SimHom.ext (SimCat.graph_comp f.unop.reindex g.unop.reindex).symm
    (SimCat.graph_comp f.unop.frame.get g.unop.frame.get).symm

/-- **Transport, read backwards**: a framed reindexing `X ⟶ Y` is a simulation of `X` by `Y`,
along the converse graphs. -/
def SimCat.transportRev (L : Relator M) : Frag M ⥤ SimCat L where
  obj X := SimCat.of L X
  map f := f.toSimRev L
  map_id _ := SimHom.ext (funext fun _ => funext fun _ => propext eq_comm)
    (funext fun _ => funext fun _ => propext eq_comm)
  map_comp f g := SimHom.ext (SimCat.graph_comp_rev f.reindex g.reindex).symm
    (SimCat.graph_comp_rev f.frame.get g.frame.get).symm

/-! ## Change of outcome kind against relators -/

variable {N : Type u → Type u} [Functor N] [LawfulFunctor N]

/-- `η` carries `LM`-related outcomes to `LN`-related outcomes. -/
def EffectMap.Preserves (η : EffectMap M N) (LM : Relator M) (LN : Relator N) : Prop :=
  ∀ {α β : Type u} (R : α → β → Prop) (x : M α) (y : M β),
    LM.rel R x y → LN.rel R (η.app x) (η.app y)

/-- `η` reflects relatedness: outcomes related after `η` were related before. -/
def EffectMap.Reflects (η : EffectMap M N) (LM : Relator M) (LN : Relator N) : Prop :=
  ∀ {α β : Type u} (R : α → β → Prop) (x : M α) (y : M β),
    LN.rel R (η.app x) (η.app y) → LM.rel R x y

/-- A simulation along `LM` is one along `LN` after a preserving change of kind. -/
theorem Sim.mapEffect {η : EffectMap M N} {LM : Relator M} {LN : Relator N}
    (hη : η.Preserves LM LN) {C A : Frag M} {P : C.Inst → A.Inst → Prop}
    {R : C.State → A.State → Prop} (h : Sim LM C A P R) :
    Sim LN ((Frag.mapEffect η).obj C) ((Frag.mapEffect η).obj A) P R :=
  fun j i hji c a hca => hη R _ _ (h j i hji c a hca)

/-- A simulation after a reflecting change of kind is one before it. -/
theorem Sim.ofMapEffect {η : EffectMap M N} {LM : Relator M} {LN : Relator N}
    (hη : η.Reflects LM LN) {C A : Frag M} {P : C.Inst → A.Inst → Prop}
    {R : C.State → A.State → Prop}
    (h : Sim LN ((Frag.mapEffect η).obj C) ((Frag.mapEffect η).obj A) P R) : Sim LM C A P R :=
  fun j i hji c a hca => hη R _ _ (h j i hji c a hca)

/-- **Change of outcome kind on simulations**: the same relations, read in `N`. -/
def SimCat.mapEffect (η : EffectMap M N) {LM : Relator M} {LN : Relator N}
    (hη : η.Preserves LM LN) : SimCat LM ⥤ SimCat LN where
  obj X := SimCat.of LN ((Frag.mapEffect η).obj X.frag)
  map f := ⟨f.inst, f.state, Sim.mapEffect hη f.sim⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Machine.RegisterFragment
