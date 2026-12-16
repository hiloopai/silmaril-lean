module

public import Silmaril.SSA.ResourceLaws.Logic.Defs

import Silmaril.Proofs.SSA.ResourceLaws.Logic

/-! New proofs of Neel Krishnaswami's logical characterizations, theory §5.1.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref Silmaril.SSA.FixIgnores
open Silmaril.SSA.AssertionPowerset (wand)
open scoped Pointwise

variable {𝔸 A W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- Box is independent of the current resource. -/
theorem box_iff {H : Type} [SepAlg H] (P : Set H) (w : H) :
    w ∈ star Set.univ ({emp} ∩ wand Set.univ P) ↔ P = Set.univ :=
  Proofs.box_iff P w

/-- Finitely supported tests suffice to detect both the result and the remainder. -/
theorem determinate_iff (F : Fam 𝔸 A W) :
    F.Determinate ↔ ∀ (s t : Finset 𝔸) (R T : Set (A × W)),
      Supports (↑s : Set 𝔸) R → Supports (↑t : Set 𝔸) T →
      splitTest F R ∩ splitTest F T ⊆ splitTest F (R ∩ T) :=
  Proofs.determinate_iff F

/-- Strict exactness is separation by every finitely supported predicate. -/
theorem sexact_iff (P : Set A) :
    P.Subsingleton ↔ ∀ (s : Finset 𝔸) (R : Set A), Supports (↑s : Set 𝔸) R →
      P ⊆ R ∨ P ⊆ Rᶜ :=
  Proofs.sexact_iff P

variable {S : Sig} {I : Model 𝔸 S W} {Γ : Ctx S} {B : S.Ty}

/-- The two independent obligations of determinate exhale. -/
theorem determinate_ex (P : Assn I (B :: Γ)) :
    (∀ γ, (P.fam γ).Determinate) ↔ Precise P.ex ∧ ∀ γ, (P.fam γ).Functional :=
  Proofs.determinate_ex P

theorem precise_meet (P : Assn I Γ) :
    Precise P ↔ ∀ γ (s t : Finset 𝔸) (R T : Set W),
      Supports (↑s : Set 𝔸) R → Supports (↑t : Set 𝔸) T →
      star (P.sat γ) R ∩ star (P.sat γ) T ⊆ star (P.sat γ) (R ∩ T) :=
  Proofs.precise_meet P

theorem available_iff (Q : Assn I (B :: Γ)) : Q.Avail ↔ Assn.Room .emp Q :=
  Proofs.available_iff Q

/-- The outer wand states that no frame can rule out all refills. -/
theorem room_wand (P : Assn I Γ) (Q : Assn I (B :: Γ)) :
    P.Room Q ↔ ∀ γ, P.sat γ ⊆ wand (wand (Q.ex.sat γ) ∅) ∅ :=
  Proofs.room_wand P Q

/-- The one-name fresh quantifier can use one fresh key or all fresh keys. -/
theorem fresh_exists (P : Assn I (B :: .base I.loc :: Γ)) :
    P.AvailNu ↔ ∀ (γ : I.env Γ) (w : W), ∃ a : 𝔸,
      a ∉ supp (𝔸 := 𝔸) γ ∧ a ∉ supp w ∧
      ∃ x p, p ∈ P.sat ((γ, I.ofName a), x) ∧ ∃ t, Join w p t :=
  Proofs.fresh_exists P

omit [Infinite 𝔸] in
/-- Induction over finitely supported predicates detects well-foundedness of
a pure supported relation. Each resource is tested separately. -/
theorem wf_tests (ρ : A → A → Prop) (D : Finset 𝔸)
    (hs : ∀ (π : FinPerm 𝔸), (∀ i ∈ D, π i = i) → ∀ x y, ρ (π • x) (π • y) ↔ ρ x y) :
    WellFounded ρ ↔ ∀ (s : Finset 𝔸) (R : Set (A × W)), Supports (↑s : Set 𝔸) R →
      ∀ w, (∀ y, (∀ x, ρ x y → (x, w) ∈ R) → (y, w) ∈ R) → ∀ x, (x, w) ∈ R :=
  Proofs.wf_tests ρ D hs

end SSA.ResourceLaws
