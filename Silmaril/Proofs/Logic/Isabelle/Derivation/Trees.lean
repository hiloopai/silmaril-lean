module

public import Silmaril.Logic.Isabelle.Derivation.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Derivation

open Silmaril.Logic.HOLLight Silmaril.Logic.Institution.Metatheory
open Silmaril.Logic.Isabelle.Pure Silmaril.Logic.Isabelle.Derivation

variable {S : HolSig} {E P : Set (Sentence S)} {Γ : List Ty} {H : List Formula} {p : Formula}

theorem derives (d : Proof E P Γ H p) : Derives (E ∪ P) Γ H p := by
  induction d with
  | extra φ h => exact .extra φ (.inl h)
  | premise φ h => exact .extra φ (.inr h)
  | reuse _ ih => exact .reuse ih
  | hyp hp h => exact .hyp hp h
  | impI hp _ ih => exact .impI hp ih
  | impE _ _ ih iq => exact .impE ih iq
  | propEqI _ _ ih iq => exact .propEqI ih iq
  | propEqE _ _ ih iq => exact .propEqE ih iq
  | propEqSymm _ ih => exact .propEqSymm ih
  | refl ht => exact .refl ht
  | substEq hp _ _ ih iq => exact .substEq hp ih iq
  | allI hA hH _ ih => exact .allI hA hH ih
  | allE ht _ ih => exact .allE ht ih

theorem nonempty (d : Derives (E ∪ P) Γ H p) : Nonempty (Proof E P Γ H p) := by
  induction d with
  | extra φ h => exact h.elim (fun he => ⟨.extra φ he⟩) (fun hp => ⟨.premise φ hp⟩)
  | reuse _ ih => exact ih.map Proof.reuse
  | hyp hp h => exact ⟨.hyp hp h⟩
  | impI hp _ ih => exact ih.map (Proof.impI hp)
  | impE _ _ ih iq => exact ih.map2 Proof.impE iq
  | propEqI _ _ ih iq => exact ih.map2 Proof.propEqI iq
  | propEqE _ _ ih iq => exact ih.map2 Proof.propEqE iq
  | propEqSymm _ ih => exact ih.map Proof.propEqSymm
  | refl ht => exact ⟨.refl ht⟩
  | substEq hp _ _ ih iq => exact ih.map2 (Proof.substEq hp) iq
  | allI hA hH _ ih => exact ih.map (Proof.allI hA hH)
  | allE ht _ ih => exact ih.map (Proof.allE ht)

end Silmaril.Proofs.Logic.Isabelle.Derivation
