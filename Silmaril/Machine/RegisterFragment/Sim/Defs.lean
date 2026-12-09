module

public import Silmaril.Machine.RegisterFragment.Defs
public import Mathlib.Logic.Relation

/-!
# Simulations of register fragments across relations

A *relator* `Relator M` lifts a relation on states to a relation on outcomes in `M`. It is
reflexive on equality, monotone, compositional, and absorbs `<$>` on either side. Instances, one
per kind of semantics, keep no successor, UB and nondeterminism apart:

| relator | `M` | `rel R x y` (concrete `x`, abstract `y`) |
| --- | --- | --- |
| `Relator.id` | `Id` | `R x y` |
| `Relator.option` | `Option` | both have no successor, or both have related successors |
| `Relator.ub` | `UB` | `y` is UB (anything refines UB), or both are related results |
| `Relator.set` | `Set` | every alternative of `x` is related to one of `y` (forward) |
| `Relator.comp` | `Functor.Comp M N` | the `M`-relator of the `N`-relator |

`Sim L C A P R` says the concrete fragment `C` is simulated by the abstract `A`: for
instructions related by `P : C.Inst → A.Inst → Prop` and states related by
`R : C.State → A.State → Prop`, the outcomes are related by `L.rel R`. Variance: both relations
go from concrete to abstract; neither needs to be a function. `Sim` composes (`Sim.comp`, along
`Relation.Comp` on instructions and states) and has identities (`Sim.refl`).

Every framed reindexing `f : X ⟶ Y` gives simulations in both directions, along the graph of
`f.reindex` on instructions and of `f.frame.get` on states (`Frag.Hom.sim`, `Frag.Hom.simRev`
in `Sim/Thms`): transport of the arrows of `Frag M` to simulations.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

universe u

/-- A relator: lifts relations on values to relations on outcomes in `M`. -/
structure Relator (M : Type u → Type u) [Functor M] where
  /-- The lifted relation. -/
  rel : ∀ {α β : Type u}, (α → β → Prop) → M α → M β → Prop
  /-- Equal outcomes are related along equality. -/
  rel_eq : ∀ {α : Type u} (x : M α), rel Eq x x
  /-- Monotone in the relation. -/
  rel_mono : ∀ {α β : Type u} {R S : α → β → Prop}, (∀ a b, R a b → S a b) →
    ∀ {x : M α} {y : M β}, rel R x y → rel S x y
  /-- Compositional. -/
  rel_comp : ∀ {α β γ : Type u} {R : α → β → Prop} {S : β → γ → Prop} {x : M α}
    {y : M β} {z : M γ}, rel R x y → rel S y z → rel (Relation.Comp R S) x z
  /-- Mapping the left side. -/
  rel_map_left : ∀ {α α' β : Type u} (f : α → α') {R : α' → β → Prop} {x : M α}
    {y : M β}, rel (fun a b => R (f a) b) x y → rel R (f <$> x) y
  /-- Mapping the right side. -/
  rel_map_right : ∀ {α β β' : Type u} (g : β → β') {R : α → β' → Prop} {x : M α}
    {y : M β}, rel (fun a b => R a (g b)) x y → rel R x (g <$> y)

namespace Relator

/-- Total deterministic steps: the relation itself. -/
def id : Relator.{u} Id where
  rel R x y := R x y
  rel_eq _ := rfl
  rel_mono h _ _ hr := h _ _ hr
  rel_comp hr hs := ⟨_, hr, hs⟩
  rel_map_left _ _ _ _ h := h
  rel_map_right _ _ _ _ h := h

/-- The relation on `Option` outcomes: no successor matches no successor. -/
def OptionRel {α β : Type u} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- Partial deterministic steps: no successor must be matched exactly. -/
def option : Relator.{u} Option where
  rel := OptionRel
  rel_eq x := by cases x <;> trivial
  rel_mono h x y hr := by
    cases x <;> cases y <;> first | trivial | exact h _ _ hr
  rel_comp {_ _ _ _ _ x y z} hr hs := by
    cases x <;> cases y <;> cases z <;>
      (first | trivial | exact ⟨_, hr, hs⟩)
  rel_map_left _ _ x y h := by cases x <;> cases y <;> exact h
  rel_map_right _ _ x y h := by cases x <;> cases y <;> exact h

/-- The relation on UB-tagged outcomes: anything refines abstract UB. -/
def UBRel {α β : Type u} (R : α → β → Prop) : UB α → UB β → Prop
  | _, .ub => True
  | .ok a, .ok b => R a b
  | .ub, .ok _ => False

/-- Deterministic steps with UB: abstract UB allows every concrete outcome. -/
def ub : Relator.{u} UB where
  rel := UBRel
  rel_eq x := by cases x <;> trivial
  rel_mono h x y hr := by
    cases x <;> cases y <;> first | trivial | exact h _ _ hr
  rel_comp {_ _ _ _ _ x y z} hr hs := by
    cases x <;> cases y <;> cases z <;>
      (first | trivial | exact ⟨_, hr, hs⟩)
  rel_map_left _ _ x y h := by cases x <;> cases y <;> exact h
  rel_map_right _ _ x y h := by cases x <;> cases y <;> exact h

/-- Nondeterministic steps: every concrete alternative has a related abstract one. -/
def set : Relator.{u} Set where
  rel R X Y := ∀ a ∈ X, ∃ b ∈ Y, R a b
  rel_eq _ a ha := ⟨a, ha, rfl⟩
  rel_mono h _ _ hr a ha := (hr a ha).imp fun _ hb => ⟨hb.1, h _ _ hb.2⟩
  rel_comp hr hs a ha :=
    let ⟨b, hb, hab⟩ := hr a ha
    let ⟨c, hc, hbc⟩ := hs b hb
    ⟨c, hc, b, hab, hbc⟩
  rel_map_left _ _ _ _ h := by
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  rel_map_right g _ _ _ h a ha :=
    let ⟨b, hb, hab⟩ := h a ha
    ⟨g b, ⟨b, hb, rfl⟩, hab⟩

/-- Composite outcomes: the outer relator of the inner one. -/
def comp {M N : Type u → Type u} [Functor M] [LawfulFunctor M] [Functor N]
    (LM : Relator M) (LN : Relator N) : Relator (Functor.Comp M N) where
  rel R x y := LM.rel (LN.rel R) x.run y.run
  rel_eq x := LM.rel_mono (fun a _ h => h ▸ LN.rel_eq a) (LM.rel_eq x.run)
  rel_mono h _ _ hr := LM.rel_mono (fun _ _ => LN.rel_mono h) hr
  rel_comp hr hs :=
    LM.rel_mono (fun _ _ ⟨_, h1, h2⟩ => LN.rel_comp h1 h2) (LM.rel_comp hr hs)
  rel_map_left f _ _ _ h :=
    LM.rel_map_left (f <$> ·) (LM.rel_mono (fun _ _ => LN.rel_map_left f) h)
  rel_map_right g _ _ _ h :=
    LM.rel_map_right (g <$> ·) (LM.rel_mono (fun _ _ => LN.rel_map_right g) h)

end Relator

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

/-- **Simulation**: the concrete fragment `C` is simulated by the abstract `A`, instruction by
instruction along `P` and state by state along `R`. -/
def Sim (L : Relator M) (C A : Frag M) (P : C.Inst → A.Inst → Prop)
    (R : C.State → A.State → Prop) : Prop :=
  ∀ j i, P j i → ∀ c a, R c a → L.rel R (C.sem j c) (A.sem i a)

end Silmaril.Machine.RegisterFragment
