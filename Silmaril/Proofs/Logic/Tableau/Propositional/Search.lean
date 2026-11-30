module

public import Silmaril.Logic.Tableau.Propositional.Search.Defs
public import Silmaril.Logic.Tableau.Propositional.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.Tableau.Propositional

open Silmaril.Logic.Tableau.Propositional

variable {P : Type} [DecidableEq P]

theorem findCertificate_spec (b : Branch P) :
    match b.findCertificate with
    | some c => c.check b = true
    | none => ∃ v, b.Holds v := by
  fun_induction Branch.findCertificate with
  | case1 b h => simp [Certificate.check, h]
  | case2 b literals h hc => simp [Certificate.check, h, hc]
  | case3 b literals h hc =>
    obtain ⟨v, hv⟩ := Classical.not_forall_not.1 (mt (hasClash_iff literals).2 hc)
    exact ⟨v, (b.next_iff v).1 (by rw [h]; exact hv)⟩
  | case4 b child h ih =>
    cases hc : child.findCertificate <;> rw [hc] at ih
    · obtain ⟨v, hv⟩ := ih
      exact ⟨v, (b.next_iff v).1 (by rw [h]; exact hv)⟩
    · simpa [Certificate.check, h] using ih
  | case5 b left right h ihLeft ihRight =>
    cases hl : left.findCertificate <;> rw [hl] at ihLeft
    · obtain ⟨v, hv⟩ := ihLeft
      exact ⟨v, (b.next_iff v).1 (by rw [h]; exact Or.inl hv)⟩
    · cases hr : right.findCertificate <;> rw [hr] at ihRight
      · obtain ⟨v, hv⟩ := ihRight
        exact ⟨v, (b.next_iff v).1 (by rw [h]; exact Or.inr hv)⟩
      · simpa [Certificate.check, h] using And.intro ihLeft ihRight

theorem exists_certificate_iff (b : Branch P) :
    (∃ c : Certificate, c.check b = true) ↔ b.Unsatisfiable := by
  constructor
  · rintro ⟨c, hc⟩
    exact Certificate.check_sound hc
  · intro hu
    have hs := findCertificate_spec b
    cases h : b.findCertificate <;> rw [h] at hs
    · obtain ⟨v, hv⟩ := hs
      exact (hu v hv).elim
    · exact ⟨_, hs⟩

end Silmaril.Proofs.Logic.Tableau.Propositional
