module

public import Silmaril.Semantics.Effects.Weighted.Thms
public import Silmaril.Semantics.Effects.Thms
public import Silmaril.Semantics.Effects.Reachability
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Order.Hom.Lattice

/-!
# Categories of observers

The source computation type is fixed. Weighted arrows reindex by direct
image along monoid homomorphisms. Projecting to values gives a functor
to exact observers with equality of observations as arrows.

Effect arrows commute with the observation and preserve binary joins and
meets. Preservation of bounds or infinite joins and meets is not required.
Forgetting either effect law leaves the arrow unchanged. The reachable
category additionally fixes the support map.
-/

@[expose] public section

namespace Silmaril.Effects.Categories

open CategoryTheory Weighted

universe u v w z

/-! ## Weighted observers and projection to values -/

section

/-- An exact observer with its weight monoid. -/
structure WObsObj (m : Type u → Type u) [Monad m] where
  W : Type u
  [instMonoidW : Monoid W]
  obs : ExactWeightedObserver m W

attribute [instance] WObsObj.instMonoidW

variable {m : Type u → Type u} [Monad m]

/-- Reindexing the source weights by `hom` gives precisely the target outcomes. -/
structure WObsMor (X Y : WObsObj m) where
  hom : X.W →* Y.W
  comm : ∀ {α : Type u} (x : m α),
    (fun p : α × X.W ↦ (p.1, hom p.2)) '' X.obs.wobs x = Y.obs.wobs x

def WObsMor.id (X : WObsObj m) : WObsMor X X where
  hom := MonoidHom.id X.W
  comm _ := by simp

def WObsMor.comp {X Y Z : WObsObj m} (f : WObsMor X Y) (g : WObsMor Y Z) :
    WObsMor X Z where
  hom := g.hom.comp f.hom
  comm x := by
    rw [← g.comm x, ← f.comm x, Set.image_image]
    rfl

instance : Category (WObsObj m) where
  Hom := WObsMor
  id := WObsMor.id
  comp := WObsMor.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- An unweighted observer with exact pure and bind. -/
structure ExactValsObj (m : Type u → Type u) [Monad m] where
  obs : ∀ {α : Type u}, m α → Set α
  pure_exact : ∀ {α : Type u} (a : α), obs (pure a) = {a}
  bind_exact : ∀ {α β : Type u} (x : m α) (f : α → m β),
    obs (x >>= f) = ⋃ a ∈ obs x, obs (f a)

/-- Two exact value observers are connected precisely when their maps agree. -/
instance : Category.{0} (ExactValsObj m) where
  Hom X Y := PLift (@X.obs = @Y.obs)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def WObsObj.forget (X : WObsObj m) : ExactValsObj m where
  obs := X.obs.toWeightedValsMap.forget
  pure_exact := X.obs.toWeightedPureObserver.forget_pure
  bind_exact := X.obs.forget_bind_exact

theorem WObsMor.forget_obs_eq {X Y : WObsObj m} (f : WObsMor X Y)
    {α : Type u} (x : m α) :
    Prod.fst '' X.obs.wobs x = Prod.fst '' Y.obs.wobs x := by
  rw [← f.comm x, Set.image_image]

/-- Forget weights in each outcome. -/
def forgetWeights (m : Type u → Type u) [Monad m] : WObsObj m ⥤ ExactValsObj m where
  obj := WObsObj.forget
  map f := ⟨funext fun _ ↦ funext fun x ↦ WObsMor.forget_obs_eq f x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end

/-! ## Ordinary effect systems -/

section

variable {m : Type u → Type v}

/-- The arrow law is the same for all three choices of effect laws. -/
structure EffectMor {E F : Type w} [CompleteLattice E] [CompleteLattice F]
    (X : EffectMap m E) (Y : EffectMap m F) where
  hom : LatticeHom E F
  comm : ∀ {α : Type u} (x : m α), hom (X.eff x) = Y.eff x

/-- Build the category from the effect map carried by each object. -/
@[instance_reducible]
def effectCategory (C : Type z) (E : C → Type w) [∀ X, CompleteLattice (E X)]
    (obs : ∀ X, EffectMap m (E X)) : Category.{w} C where
  Hom X Y := EffectMor (obs X) (obs Y)
  id X := ⟨LatticeHom.id (E X), fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun x ↦ (congrArg g.hom (f.comm x)).trans (g.comm x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A complete lattice equipped with a two-sided effect observer. -/
structure EffObsObj (m : Type u → Type v) [Bind m] where
  E : Type w
  [instCL : CompleteLattice E]
  obs : EffectObserver m E

/-- An effect system with the join upper bound. -/
structure JoinEffObsObj (m : Type u → Type v) [Bind m] where
  E : Type w
  [instCL : CompleteLattice E]
  obs : JoinUpperObserver m E

/-- An effect system with the meet lower bound. -/
structure MeetEffObsObj (m : Type u → Type v) [Bind m] where
  E : Type w
  [instCL : CompleteLattice E]
  obs : MeetLowerObserver m E

attribute [instance] EffObsObj.instCL JoinEffObsObj.instCL MeetEffObsObj.instCL

variable [Bind m]

instance : Category (EffObsObj m) :=
  effectCategory _ EffObsObj.E fun X ↦ X.obs.toEffectMap

instance : Category (JoinEffObsObj m) :=
  effectCategory _ JoinEffObsObj.E fun X ↦ X.obs.toEffectMap

instance : Category (MeetEffObsObj m) :=
  effectCategory _ MeetEffObsObj.E fun X ↦ X.obs.toEffectMap

abbrev EffObsMor (X Y : EffObsObj m) := EffectMor X.obs.toEffectMap Y.obs.toEffectMap

def EffObsObj.toJoinEff (X : EffObsObj m) : JoinEffObsObj m :=
  ⟨X.E, X.obs.toJoinUpperObserver⟩

def EffObsObj.toMeetEff (X : EffObsObj m) : MeetEffObsObj m :=
  ⟨X.E, X.obs.toMeetLowerObserver⟩

/-- Retain the upper bound and the underlying lattice homomorphism. -/
def forgetMeet (m : Type u → Type v) [Bind m] : EffObsObj m ⥤ JoinEffObsObj m where
  obj := EffObsObj.toJoinEff
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Retain the lower bound and the underlying lattice homomorphism. -/
def forgetJoin (m : Type u → Type v) [Bind m] : EffObsObj m ⥤ MeetEffObsObj m where
  obj := EffObsObj.toMeetEff
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

end

/-! ## Reachable effect systems with fixed support -/

variable {m : Type u → Type u} [Bind m]

/-- A two-sided reachable observer over the given map of reachable values. -/
structure ReachEffObsObj (support : ValsMap m) where
  E : Type w
  [instCL : CompleteLattice E]
  obs : ReachableEffectObserver m E
  support_eq : obs.toValsMap = support

attribute [instance] ReachEffObsObj.instCL

/-- Normal outcomes supply the support. Persistent terminal outcomes supply
the effect in `Set I`. -/
def ReachEffObsObj.ofExtended {I : Type u} (o : ExtendedValsObserver m I) :
    ReachEffObsObj (⟨o.toExtendedValsMap.finiteSupport⟩ : ValsMap m) :=
  ⟨Set I, Reachability.extendedValsObserver_toReachableEffectObserver o, rfl⟩

variable {support : ValsMap m}

instance : Category (ReachEffObsObj support) :=
  effectCategory _ ReachEffObsObj.E fun X ↦ X.obs.toEffectMap

abbrev ReachEffObsMor (X Y : ReachEffObsObj support) :=
  EffectMor X.obs.toEffectMap Y.obs.toEffectMap

/-- All arrows preserve reachability since both endpoints have the specified support. -/
theorem ReachEffObsMor.comm_vals {X Y : ReachEffObsObj support} (_f : ReachEffObsMor X Y)
    {α : Type u} (x : m α) : X.obs.vals x = Y.obs.vals x :=
  congrArg (fun s : ValsMap m ↦ s.vals x) (X.support_eq.trans Y.support_eq.symm)

/-- Widening to all inputs increases the join and decreases the meet.
Both bounds follow even when the support is empty. -/
def ReachEffObsObj.toEffObsObj (X : ReachEffObsObj support) : EffObsObj m :=
  ⟨X.E, X.obs.toEffectObserver⟩

def ReachEffObsMor.toEffObsMor {X Y : ReachEffObsObj support} (f : ReachEffObsMor X Y) :
    EffObsMor X.toEffObsObj Y.toEffObsObj := f

/-- Forget the support and weaken the reachable laws to the ordinary laws. -/
def forgetReachability (support : ValsMap m) : ReachEffObsObj support ⥤ EffObsObj m where
  obj := ReachEffObsObj.toEffObsObj
  map f := ReachEffObsMor.toEffObsMor f
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Effects.Categories

end
