module

public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

theorem proof_mem_powerset_bind {Δ A B : Type u} (f : Δ ⟶ Set A) (g : Δ ⊗ A ⟶ Set B) (d : Δ) (b : B) :
    @Membership.mem B (Set B) _ (powersetStrong.bind f g d) b ↔ ∃ a, a ∈ f d ∧ b ∈ g (d, a) := by
  refine (mem_powerset_ext g (powersetStr Δ A (d, f d)) b).trans ?_
  constructor
  · rintro ⟨⟨d', a⟩, ⟨e, ha⟩, hb⟩
    change d' = d at e
    subst e
    exact ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨(d, a), ⟨rfl, ha⟩, hb⟩

open Distributive

theorem proof_powerset_fixpoint {X Y : Type u} (f : X ⟶ powersetMonad.obj (Y ⊕ₒ X)) :
    powersetDagger f = f ≫ powersetStrong.ext (desc (powersetStrong.unit Y) (powersetDagger f)) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => Set.ext fun y => ?_
  refine (reach_fix _ x y).trans ?_
  refine Iff.trans ?_ (mem_powerset_ext _ (f x) y).symm
  refine exists_congr fun z => and_congr Iff.rfl ?_
  cases z <;> exact Iff.rfl

theorem proof_powerset_naturality {X Y Z : Type u}
    (f : X ⟶ powersetMonad.obj (Y ⊕ₒ X)) (g : Y ⟶ powersetMonad.obj Z) :
    powersetDagger f ≫ powersetStrong.ext g =
      powersetDagger (f ≫ powersetStrong.ext
        (desc (g ≫ powersetMonad.map (inl Z X)) (inr Z X ≫ powersetStrong.unit (Z ⊕ₒ X)))) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => Set.ext fun z => ?_
  refine (mem_powerset_ext g _ z).trans ?_
  refine (reach_nat (fun x => f x) (fun y => g y) _ ?_ ?_ x z).symm
  · intro x z
    refine (mem_powerset_ext _ (f x) _).trans ?_
    constructor
    · rintro ⟨v, hv, hz⟩
      cases v with
      | inl y =>
        obtain ⟨z', hz', e⟩ := hz
        cases e
        exact ⟨y, hv, hz'⟩
      | inr x' => cases hz
    · rintro ⟨y, hy, hz⟩
      exact ⟨.inl y, hy, z, hz, rfl⟩
  · intro x x'
    refine (mem_powerset_ext _ (f x) _).trans ?_
    constructor
    · rintro ⟨v, hv, h⟩
      cases v with
      | inl y =>
        obtain ⟨z', _, e⟩ := h
        cases e
      | inr x'' =>
        cases h
        exact hv
    · intro h
      exact ⟨.inr x', h, rfl⟩

theorem proof_powerset_codiagonal {X Y : Type u} (f : X ⟶ powersetMonad.obj ((Y ⊕ₒ X) ⊕ₒ X)) :
    powersetDagger (f ≫ powersetMonad.map (desc (𝟙 (Y ⊕ₒ X)) (inr Y X))) =
      powersetDagger (powersetDagger f) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => Set.ext fun y => ?_
  refine reach_codiag (fun x => f x) _ ?_ ?_ x y
  · intro x y
    constructor
    · rintro ⟨v, hv, e⟩
      rcases v with (y' | x') | x'
      · cases e; exact hv
      · cases e
      · cases e
    · intro h
      exact ⟨_, h, rfl⟩
  · intro x x'
    constructor
    · rintro ⟨v, hv, e⟩
      rcases v with (y' | x'') | x''
      · cases e
      · cases e; exact .inl hv
      · cases e; exact .inr hv
    · rintro (h | h)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, rfl⟩

theorem proof_powerset_uniformity {X Y Z : Type u}
    (f : X ⟶ powersetMonad.obj (Y ⊕ₒ X)) (g : Z ⟶ powersetMonad.obj (Y ⊕ₒ Z))
    (h : X ⟶ Z) (hyp : f ≫ powersetMonad.map (desc (inl Y Z) (h ≫ inr Y Z)) = h ≫ g) :
    powersetDagger f = h ≫ powersetDagger g := by
  have hyp' : ∀ (x : X) (w : Y ⊕ Z), @Membership.mem _ (Set (Y ⊕ Z)) _ (g (h x)) w ↔
      ∃ v, @Membership.mem _ (Set (Y ⊕ X)) _ (f x) v ∧ desc (inl Y Z) (h ≫ inr Y Z) v = w := by
    intro x w
    have e := congrArg (fun k : X ⟶ powersetMonad.obj (Y ⊕ Z) => k x) hyp
    exact Iff.of_eq (congrArg (fun s : Set (Y ⊕ Z) => w ∈ s) e.symm)
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => Set.ext fun y => ?_
  refine reach_unif (fun x => f x) (fun z => g z) (fun x => h x) ?_ ?_ x y
  · intro x y
    refine (hyp' x _).trans ?_
    constructor
    · rintro ⟨v, hv, e⟩
      cases v with
      | inl y' => cases e; exact hv
      | inr x' => cases e
    · intro hy
      exact ⟨_, hy, rfl⟩
  · intro x x'
    refine (hyp' x _).trans ?_
    constructor
    · rintro ⟨v, hv, e⟩
      cases v with
      | inl y' => cases e
      | inr x₁ => cases e; exact ⟨x₁, hv, rfl⟩
    · rintro ⟨x₁, hx₁, rfl⟩
      exact ⟨_, hx₁, rfl⟩

theorem proof_powerset_strength (Δ : Type u) {X Y : Type u} (f : X ⟶ powersetMonad.obj (Y ⊕ₒ X)) :
    Δ ◁ powersetDagger f ≫ powersetStr Δ Y =
      powersetDagger (Δ ◁ f ≫ powersetStr Δ (Y ⊕ₒ X) ≫ powersetMonad.map (distl Δ Y X)) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun (p : Δ × X) => Set.ext fun q => ?_
  obtain ⟨d, x⟩ := p
  obtain ⟨d', y⟩ := q
  refine (reach_str (fun x => f x) _ ?_ ?_ d x d' y).symm
  · intro d x d' y
    constructor
    · rintro ⟨⟨d₀, v⟩, ⟨e₀, hv⟩, e⟩
      cases v with
      | inl y₀ => cases e; exact ⟨e₀, hv⟩
      | inr x₀ => cases e
    · rintro ⟨rfl, hy⟩
      exact ⟨(d', .inl y), ⟨rfl, hy⟩, rfl⟩
  · intro d x d' x'
    constructor
    · rintro ⟨⟨d₀, v⟩, ⟨e₀, hv⟩, e⟩
      cases v with
      | inl y₀ => cases e
      | inr x₀ => cases e; exact ⟨e₀, hv⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨(d', .inr x'), ⟨rfl, hx⟩, rfl⟩

end TypeModel

end SSA
