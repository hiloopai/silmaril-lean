module

public import Silmaril.Logic.Halting.Hets.Defs
public import Silmaril.Logic.Halting.Theory.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.Halting.Hets

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Institution.Examples
open Silmaril.Logic.CommonLogic
open Silmaril.Logic.Halting
open Silmaril.Logic.Halting.Hets

universe v
variable {P : Type} {C : Computation.{0, v} P}

private theorem cons_holds {V : P → Prop} {Γ : List (PL.Formula P)} {p : PL.Formula P}
    (hp : p.eval V) (hΓ : ∀ q ∈ Γ, q.eval V) : ∀ q ∈ p :: Γ, q.eval V := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact hΓ q hq

theorem proof_sound {Γ : List (PL.Formula P)} {φ : PL.Formula P} (d : Proof C Γ φ)
    (M : PL.Model P) (hFacts : ∀ p, Nonempty (Fact C p) → p.eval M.val)
    (hΓ : ∀ p ∈ Γ, p.eval M.val) : φ.eval M.val := by
  induction d with
  | hyp hp => exact hΓ _ hp
  | fact h => exact hFacts _ ⟨h⟩
  | impI _ ih => exact fun hp => ih (cons_holds hp hΓ)
  | impE _ _ ih₁ ih₂ => exact ih₁ hΓ (ih₂ hΓ)
  | botE _ ih => exact False.elim (ih hΓ)
  | dne _ ih => exact Classical.not_not.mp (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ, ih₂ hΓ⟩
  | andL _ ih => exact (ih hΓ).1
  | andR _ ih => exact (ih hΓ).2
  | orL _ ih => exact Or.inl (ih hΓ)
  | orR _ ih => exact Or.inr (ih hΓ)
  | orE _ _ _ ih ih₁ ih₂ =>
    exact (ih hΓ).elim (fun hp => ih₁ (cons_holds hp hΓ)) (fun hq => ih₂ (cons_holds hq hΓ))

theorem propositionalModels (C : Computation.{0, v} P) :
    propositionalModel C ∈ (PL.room P).modelsOf (propositional C).axioms := by
  intro φ hφ
  obtain ⟨h⟩ := hφ
  cases h with
  | halts p witness accepted => exact ⟨witness, accepted⟩

theorem commonLogicRepresents (C : Computation.{0, v} P)
    (source : (propositional C).Represents (propositionalModel C) C) :
    (commonLogic C).Represents (commonLogicModel C) C := by
  intro φ
  change (Core.room _).Sat (commonLogicModel C)
    (ManySorted.sentence (PLtoFOL.sen (propositionalSentence φ))) ↔ φ.Sat C
  exact (ManySorted.Expansion.expanded_satisfaction (caslFOLModel C) _).trans
    ((PLtoFOL.sat (caslFOLModel C) _).trans (source φ))

theorem models_translated {R : Room.{0, 0, 1}} {c : PL.room P ⟶ R} {M : R.Mod}
    (represents : ((propositional C).map c).Represents M C) :
    M ∈ R.modelsOf ((propositional C).map c).axioms := by
  rintro _ ⟨_, ⟨fact⟩, rfl⟩
  cases fact with
  | halts p witness accepted => exact (represents (.halts p)).mpr ⟨witness, accepted⟩

end Silmaril.Proofs.Logic.Halting.Hets
