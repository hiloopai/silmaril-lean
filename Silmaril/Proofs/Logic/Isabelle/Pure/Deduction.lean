module

public import Silmaril.Proofs.Logic.Isabelle.Pure.Substitution
public import Silmaril.Proofs.Logic.Isabelle.Pure.Reduct

public section

namespace Silmaril.Proofs.Logic.Isabelle.Pure

open Silmaril.Logic.HOLLight
open Silmaril.Logic.Institution.Metatheory
open Silmaril.Logic.Isabelle.Pure

universe u

variable {S T : HolSig} {E : Set (Sentence S)} {Γ : List Ty} {H : List Formula} {p : Formula}

theorem wellFormed (d : Derives E Γ H p) : p.WellFormed S Γ := by
  induction d with
  | extra φ _ => exact φ.property
  | @reuse Γ H p _ ih =>
    rw [← subst_id p]
    exact subst_wellFormed ih .bvar (by simp)
  | hyp hp _ => exact hp
  | impI hp _ ih => exact ⟨hp, ih⟩
  | impE _ _ ih _ | propEqE _ _ ih _ => exact ih.2
  | propEqI _ _ ih _ => exact ih
  | propEqSymm _ ih => exact ⟨ih.2, ih.1⟩
  | refl ht => exact ⟨ht, ht⟩
  | substEq hp _ _ ih _ => exact instantiate_wellFormed hp ih.2
  | allI hA _ _ ih => exact ⟨hA, ih⟩
  | allE ht _ ih => exact instantiate_wellFormed ih.2 ht

theorem map_cut (h : S ≤ T) {F : Set (Sentence T)}
    (he : ∀ φ ∈ E, Derives F [] [] φ.val)
    (d : Derives E Γ H p) : Derives F Γ H p := by
  induction d with
  | extra φ hm => exact he φ hm
  | reuse _ ih => exact .reuse ih
  | hyp hp hm => exact .hyp (wellFormed_of_le h hp) hm
  | impI hp _ ih => exact .impI (wellFormed_of_le h hp) ih
  | impE _ _ ih iq => exact .impE ih iq
  | propEqI _ _ ih iq => exact .propEqI ih iq
  | propEqE _ _ ih iq => exact .propEqE ih iq
  | propEqSymm _ ih => exact .propEqSymm ih
  | refl ht => exact .refl (HOL.hasType_of_le h ht)
  | substEq hp _ _ ih iq => exact .substEq (wellFormed_of_le h hp) ih iq
  | allI hA hH _ ih =>
    exact .allI (HOL.Ty.wellFormed_of_prefix h.1 hA)
      (fun q hq => wellFormed_of_le h (hH q hq)) ih
  | allE ht _ ih => exact .allE (HOL.hasType_of_le h ht) ih

theorem sound_at (d : Derives E Γ H p) (M : Silmaril.Logic.Isabelle.Pure.Model.{u} S)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M.object ρ) (π : Nat → Prop)
    (hE : ∀ φ ∈ E, Holds M ρ ν π BoundEnv.empty φ.val)
    (η : BoundEnv M.object ρ Γ) (hH : ∀ q ∈ H, Holds M ρ ν π η q) :
    Holds M ρ ν π η p := by
  induction d with
  | extra φ he =>
    have eq : η = BoundEnv.empty := by funext i A hi; simp at hi
    exact eq.symm ▸ hE φ he
  | @reuse Γ H p dp ih =>
    rw [← subst_id p]
    exact (holds_subst_iff (wellFormed dp) .bvar BoundEnv.empty η (by simp)).mpr
      (ih BoundEnv.empty (by simp))
  | hyp _ hp => exact hH _ hp
  | impI _ _ ih => exact fun hp => ih η (List.forall_mem_cons.mpr ⟨hp, hH⟩)
  | impE _ _ ih iq => exact ih η hH (iq η hH)
  | propEqI _ _ ih iq => exact ⟨ih η hH, iq η hH⟩
  | propEqE _ _ ih iq => exact (ih η hH).mp (iq η hH)
  | propEqSymm _ ih => exact (ih η hH).symm
  | refl ht =>
    obtain ⟨x, hx⟩ := ht.eval_exists M.object ρ ν η
    exact ⟨x, hx, hx⟩
  | substEq hp _ _ ih iq =>
    obtain ⟨_, hs, ht⟩ := ih η hH
    exact (holds_instantiate_iff hp ht).mpr ((holds_instantiate_iff hp hs).mp (iq η hH))
  | allI _ hw _ ih =>
    intro x
    apply ih (η.extend x)
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact (holds_subst_iff (hw r hr) _ η (η.extend x)
      (fun i _ hi hB => Eval.bvar (i := i + 1) (η.extend x) hi hB)).mpr (hH r hr)
  | allE ht dp ih =>
    obtain ⟨x, hx⟩ := ht.eval_exists M.object ρ ν η
    exact (holds_instantiate_iff (wellFormed dp).2 hx).mpr (ih η hH x)

end Silmaril.Proofs.Logic.Isabelle.Pure
