module

public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.RelMonad.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

section Reach

variable {Δ X X' Y Z : Type u}

/-- Fixpoint. -/
theorem reach_fix (f : X → Set (Y ⊕ X)) (x : X) (y : Y) :
    Reach f x y ↔ ∃ z, z ∈ f x ∧ y ∈ Sum.elim (fun y' => ({y'} : Set Y)) (fun x' => {y | Reach f x' y}) z :=
  proof_reach_fix f x y

/-- Naturality. -/
theorem reach_nat (f : X → Set (Y ⊕ X)) (g : Y → Set Z) (f' : X → Set (Z ⊕ X))
    (hl : ∀ x z, Sum.inl z ∈ f' x ↔ ∃ y, Sum.inl y ∈ f x ∧ z ∈ g y)
    (hr : ∀ x x', Sum.inr x' ∈ f' x ↔ Sum.inr x' ∈ f x) (x : X) (z : Z) :
    Reach f' x z ↔ ∃ y, Reach f x y ∧ z ∈ g y :=
  proof_reach_nat f g f' hl hr x z

/-- Codiagonal. -/
theorem reach_codiag (f : X → Set ((Y ⊕ X) ⊕ X)) (f' : X → Set (Y ⊕ X))
    (hl : ∀ x y, Sum.inl y ∈ f' x ↔ Sum.inl (Sum.inl y) ∈ f x)
    (hr : ∀ x x', Sum.inr x' ∈ f' x ↔ Sum.inl (Sum.inr x') ∈ f x ∨ Sum.inr x' ∈ f x)
    (x : X) (y : Y) :
    Reach f' x y ↔ Reach (fun x => {v | Reach f x v}) x y :=
  proof_reach_codiag f f' hl hr x y

/-- Uniformity. -/
theorem reach_unif (f : X → Set (Y ⊕ X)) (g : X' → Set (Y ⊕ X')) (h : X → X')
    (hl : ∀ x y, Sum.inl y ∈ g (h x) ↔ Sum.inl y ∈ f x)
    (hr : ∀ x x', Sum.inr x' ∈ g (h x) ↔ ∃ x₁, Sum.inr x₁ ∈ f x ∧ x' = h x₁) (x : X) (y : Y) :
    Reach f x y ↔ Reach g (h x) y :=
  proof_reach_unif f g h hl hr x y

/-- Strength. -/
theorem reach_str (f : X → Set (Y ⊕ X)) (F : Δ × X → Set ((Δ × Y) ⊕ (Δ × X)))
    (hl : ∀ d x d' y, Sum.inl (d', y) ∈ F (d, x) ↔ d' = d ∧ Sum.inl y ∈ f x)
    (hr : ∀ d x d' x', Sum.inr (d', x') ∈ F (d, x) ↔ d' = d ∧ Sum.inr x' ∈ f x)
    (d : Δ) (x : X) (d' : Δ) (y : Y) :
    Reach F (d, x) (d', y) ↔ d' = d ∧ Reach f x y :=
  proof_reach_str f F hl hr d x d' y

/-- Reachability for the loop body `ĝ` of proofs.md §1.9 is a run of `g` in the sense of
`Rel.Run`. -/
theorem reach_hat (g : Δ × X → Set (Y ⊕ X)) (G : Δ × X → Set (Y ⊕ (Δ × X)))
    (hl : ∀ p y, Sum.inl y ∈ G p ↔ Sum.inl y ∈ g p)
    (hr : ∀ d x d' x', Sum.inr (d', x') ∈ G (d, x) ↔ d' = d ∧ Sum.inr x' ∈ g (d, x))
    (d : Δ) (x : X) (y : Y) :
    Reach G (d, x) y ↔ Rel.Run g d x y :=
  proof_reach_hat g G hl hr d x y

end Reach

/-- The powerset monad is strong. -/
def powersetStrong : StrongMonad (Type u) where
  toMonad := powersetMonad
  str Δ X := powersetStr Δ X
  str_naturality := by exact @proof_powerset_str_naturality
  str_leftUnitor := by exact @proof_powerset_str_leftUnitor
  str_associator := by exact @proof_powerset_str_associator
  str_eta := by exact @proof_powerset_str_eta
  str_mu := by exact @proof_powerset_str_mu

/-! ### Membership in the derived operations -/

theorem mem_powerset_ext {A B : Type u} (k : A ⟶ Set B) (s : Set A) (b : B) :
    @Membership.mem B (Set B) _ (powersetStrong.ext k s) b ↔ ∃ a, a ∈ s ∧ b ∈ k a :=
  ⟨fun ⟨_, ⟨a, ha, e⟩, hb⟩ => ⟨a, ha, e ▸ hb⟩, fun ⟨a, ha, hb⟩ => ⟨_, ⟨a, ha, rfl⟩, hb⟩⟩

end TypeModel

end SSA
