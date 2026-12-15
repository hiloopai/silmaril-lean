module

public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

section Reach

variable {Δ X X' Y Z : Type u}

theorem proof_reach_fix (f : X → Set (Y ⊕ X)) (x : X) (y : Y) :
    Reach f x y ↔ ∃ z, z ∈ f x ∧ y ∈ Sum.elim (fun y' => ({y'} : Set Y)) (fun x' => {y | Reach f x' y}) z := by
  constructor
  · intro r
    cases r with
    | done h => exact ⟨.inl y, h, rfl⟩
    | step h r' => exact ⟨.inr _, h, r'⟩
  · rintro ⟨z, hz, hy⟩
    cases z with
    | inl y' => cases hy; exact .done hz
    | inr x' => exact .step hz hy

theorem proof_reach_nat (f : X → Set (Y ⊕ X)) (g : Y → Set Z) (f' : X → Set (Z ⊕ X))
    (hl : ∀ x z, Sum.inl z ∈ f' x ↔ ∃ y, Sum.inl y ∈ f x ∧ z ∈ g y)
    (hr : ∀ x x', Sum.inr x' ∈ f' x ↔ Sum.inr x' ∈ f x) (x : X) (z : Z) :
    Reach f' x z ↔ ∃ y, Reach f x y ∧ z ∈ g y := by
  constructor
  · intro r
    induction r with
    | done h =>
      obtain ⟨y, hy, hz⟩ := (hl _ _).1 h
      exact ⟨y, .done hy, hz⟩
    | step h _ ih =>
      obtain ⟨y, r, hz⟩ := ih
      exact ⟨y, .step ((hr _ _).1 h) r, hz⟩
  · rintro ⟨y, r, hz⟩
    induction r with
    | done h => exact .done ((hl _ _).2 ⟨_, h, hz⟩)
    | step h _ ih => exact .step ((hr _ _).2 h) (ih hz)

theorem proof_reach_codiag (f : X → Set ((Y ⊕ X) ⊕ X)) (f' : X → Set (Y ⊕ X))
    (hl : ∀ x y, Sum.inl y ∈ f' x ↔ Sum.inl (Sum.inl y) ∈ f x)
    (hr : ∀ x x', Sum.inr x' ∈ f' x ↔ Sum.inl (Sum.inr x') ∈ f x ∨ Sum.inr x' ∈ f x)
    (x : X) (y : Y) :
    Reach f' x y ↔ Reach (fun x => {v | Reach f x v}) x y := by
  constructor
  · intro r
    induction r with
    | done h => exact Reach.done (Reach.done ((hl _ _).1 h))
    | step h _ ih =>
      rcases (hr _ _).1 h with h | h
      · exact Reach.step (Reach.done h) ih
      · cases ih with
        | done h' => exact Reach.done (Reach.step h h')
        | step h' r' => exact Reach.step (Reach.step h h') r'
  · have inner : ∀ {x : X} {v : Y ⊕ X}, Reach f x v →
        (∀ y, v = .inl y → Reach f' x y) ∧
        (∀ x' y, v = .inr x' → Reach f' x' y → Reach f' x y) := by
      intro x v r
      induction r with
      | done h =>
        exact ⟨by rintro y rfl; exact .done ((hl _ _).2 h),
          by rintro x' y rfl r'; exact .step ((hr _ _).2 (.inl h)) r'⟩
      | step h _ ih =>
        exact ⟨by rintro y rfl; exact .step ((hr _ _).2 (.inr h)) (ih.1 y rfl),
          by rintro x' y rfl r'; exact .step ((hr _ _).2 (.inr h)) (ih.2 x' y rfl r')⟩
    intro r
    induction r with
    | done h => exact (inner h).1 _ rfl
    | step h _ ih => exact (inner h).2 _ _ rfl ih

theorem proof_reach_unif (f : X → Set (Y ⊕ X)) (g : X' → Set (Y ⊕ X')) (h : X → X')
    (hl : ∀ x y, Sum.inl y ∈ g (h x) ↔ Sum.inl y ∈ f x)
    (hr : ∀ x x', Sum.inr x' ∈ g (h x) ↔ ∃ x₁, Sum.inr x₁ ∈ f x ∧ x' = h x₁) (x : X) (y : Y) :
    Reach f x y ↔ Reach g (h x) y := by
  constructor
  · intro r
    induction r with
    | done hy => exact .done ((hl _ _).2 hy)
    | step hx _ ih => exact .step ((hr _ _).2 ⟨_, hx, rfl⟩) ih
  · have bwd : ∀ {x' : X'} {y : Y}, Reach g x' y → ∀ x, x' = h x → Reach f x y := by
      intro x' y r
      induction r with
      | done hy => rintro x rfl; exact .done ((hl _ _).1 hy)
      | step hx _ ih =>
        rintro x rfl
        obtain ⟨x₁, hx₁, rfl⟩ := (hr _ _).1 hx
        exact .step hx₁ (ih x₁ rfl)
    exact fun r => bwd r x rfl

theorem proof_reach_str (f : X → Set (Y ⊕ X)) (F : Δ × X → Set ((Δ × Y) ⊕ (Δ × X)))
    (hl : ∀ d x d' y, Sum.inl (d', y) ∈ F (d, x) ↔ d' = d ∧ Sum.inl y ∈ f x)
    (hr : ∀ d x d' x', Sum.inr (d', x') ∈ F (d, x) ↔ d' = d ∧ Sum.inr x' ∈ f x)
    (d : Δ) (x : X) (d' : Δ) (y : Y) :
    Reach F (d, x) (d', y) ↔ d' = d ∧ Reach f x y := by
  constructor
  · have fwd : ∀ {p : Δ × X} {q : Δ × Y}, Reach F p q → q.1 = p.1 ∧ Reach f p.2 q.2 := by
      intro p q r
      induction r with
      | @done p q h =>
        obtain ⟨d, x⟩ := p; obtain ⟨d', y⟩ := q
        obtain ⟨e, h'⟩ := (hl _ _ _ _).1 h
        exact ⟨e, .done h'⟩
      | @step p p' q h _ ih =>
        obtain ⟨d, x⟩ := p; obtain ⟨d₁, x₁⟩ := p'; obtain ⟨d', y⟩ := q
        obtain ⟨e, h'⟩ := (hr _ _ _ _).1 h
        exact ⟨ih.1.trans e, .step h' ih.2⟩
    exact fun r => fwd r
  · rintro ⟨rfl, r⟩
    induction r with
    | done h => exact .done ((hl _ _ _ _).2 ⟨rfl, h⟩)
    | step h _ ih => exact .step ((hr _ _ _ _).2 ⟨rfl, h⟩) ih

theorem proof_reach_hat (g : Δ × X → Set (Y ⊕ X)) (G : Δ × X → Set (Y ⊕ (Δ × X)))
    (hl : ∀ p y, Sum.inl y ∈ G p ↔ Sum.inl y ∈ g p)
    (hr : ∀ d x d' x', Sum.inr (d', x') ∈ G (d, x) ↔ d' = d ∧ Sum.inr x' ∈ g (d, x))
    (d : Δ) (x : X) (y : Y) :
    Reach G (d, x) y ↔ Rel.Run g d x y := by
  constructor
  · have fwd : ∀ {p : Δ × X} {y : Y}, Reach G p y → Rel.Run g p.1 p.2 y := by
      intro p y r
      induction r with
      | done h => exact .done ((hl _ _).1 h)
      | @step p p' y h _ ih =>
        obtain ⟨d, x⟩ := p; obtain ⟨d₁, x₁⟩ := p'
        obtain ⟨rfl, h'⟩ := (hr _ _ _ _).1 h
        exact .step h' ih
    exact fun r => fwd r
  · intro r
    induction r with
    | done h => exact .done ((hl _ _).2 h)
    | step h _ ih => exact .step ((hr _ _ _ _).2 ⟨rfl, h⟩) ih

end Reach

/-- Morphisms of the category of types are equal when they are equal as functions. -/
private theorem hom_funext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  ext x; exact h x

theorem proof_powerset_str_naturality {Δ Δ' X X' : Type u} (u : Δ ⟶ Δ') (f : X ⟶ X') :
    (u ⊗ₘ powersetMonad.map f) ≫ powersetStr Δ' X' = powersetStr Δ X ≫ powersetMonad.map (u ⊗ₘ f) := by
  refine hom_funext fun (p : Δ × Set X) => ?_
  obtain ⟨d, s⟩ := p
  refine Set.ext fun q => ?_
  obtain ⟨d', x'⟩ := q
  change (d' = u d ∧ ∃ x, x ∈ s ∧ f x = x') ↔
    ∃ q : Δ × X, (q.1 = d ∧ q.2 ∈ s) ∧ (u q.1, f q.2) = (d', x')
  constructor
  · rintro ⟨rfl, x, hx, rfl⟩
    exact ⟨(d, x), ⟨rfl, hx⟩, rfl⟩
  · rintro ⟨⟨d₀, x⟩, ⟨e₀, hx⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨congrArg u e₀, x, hx, rfl⟩

theorem proof_powerset_str_leftUnitor (X : Type u) :
    powersetStr (𝟙_ (Type u)) X ≫ powersetMonad.map (λ_ X).hom = (λ_ (powersetMonad.obj X)).hom := by
  refine hom_funext fun (p : PUnit × Set X) => ?_
  obtain ⟨d, s⟩ := p
  refine Set.ext fun x => ?_
  change (∃ q : PUnit × X, (q.1 = d ∧ q.2 ∈ s) ∧ q.2 = x) ↔ x ∈ s
  constructor
  · rintro ⟨⟨_, x⟩, ⟨_, hx⟩, rfl⟩
    exact hx
  · intro hx
    exact ⟨(d, x), ⟨rfl, hx⟩, rfl⟩

theorem proof_powerset_str_associator (A B X : Type u) :
    powersetStr (A ⊗ B) X ≫ powersetMonad.map (α_ A B X).hom =
      (α_ A B (powersetMonad.obj X)).hom ≫ A ◁ powersetStr B X ≫ powersetStr A (B ⊗ X) := by
  refine hom_funext fun (p : (A × B) × Set X) => ?_
  obtain ⟨⟨a, b⟩, s⟩ := p
  refine Set.ext fun q => ?_
  obtain ⟨a', b', x⟩ := q
  change (∃ q : (A × B) × X, (q.1 = (a, b) ∧ q.2 ∈ s) ∧ (q.1.1, q.1.2, q.2) = (a', b', x)) ↔
    a' = a ∧ b' = b ∧ x ∈ s
  constructor
  · rintro ⟨⟨⟨a₀, b₀⟩, x₀⟩, ⟨e₀, hx⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₀
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    exact ⟨rfl, rfl, hx⟩
  · rintro ⟨rfl, rfl, hx⟩
    exact ⟨((a', b'), x), ⟨rfl, hx⟩, rfl⟩

theorem proof_powerset_str_eta (Δ X : Type u) :
    Δ ◁ powersetMonad.η.app X ≫ powersetStr Δ X = powersetMonad.η.app (Δ ⊗ X) := by
  refine hom_funext fun p => ?_
  obtain ⟨d, x⟩ := p
  refine Set.ext fun q => ?_
  obtain ⟨d', x'⟩ := q
  change (d' = d ∧ x' = x) ↔ (d', x') = (d, x)
  exact ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂, fun h => Prod.mk.inj h⟩

theorem proof_powerset_str_mu (Δ X : Type u) :
    Δ ◁ powersetMonad.μ.app X ≫ powersetStr Δ X =
      powersetStr Δ (powersetMonad.obj X) ≫ powersetMonad.map (powersetStr Δ X) ≫
        powersetMonad.μ.app (Δ ⊗ X) := by
  refine hom_funext fun (p : Δ × Set (Set X)) => ?_
  obtain ⟨d, S⟩ := p
  refine Set.ext fun q => ?_
  obtain ⟨d', x⟩ := q
  change (d' = d ∧ ∃ s, s ∈ S ∧ x ∈ s) ↔
    ∃ t : Set (Δ × X), (∃ q : Δ × Set X, (q.1 = d ∧ q.2 ∈ S) ∧
      {q' : Δ × X | q'.1 = q.1 ∧ q'.2 ∈ q.2} = t) ∧ (d', x) ∈ t
  constructor
  · rintro ⟨rfl, s, hs, hx⟩
    exact ⟨_, ⟨(d', s), ⟨rfl, hs⟩, rfl⟩, rfl, hx⟩
  · rintro ⟨_, ⟨⟨d₀, s⟩, ⟨e₀, hs⟩, rfl⟩, e, hx⟩
    exact ⟨e.trans e₀, s, hs, hx⟩

end TypeModel

end SSA
