module

public import Silmaril.Logic.Halting.ZFC.Certificates.Defs
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Completeness

@[expose] public section

namespace Silmaril.Logic.Halting.ZFC.Certificates

open SetTheory.Inductive

/-- The checker can reconstruct every native derivation, including every axiom and rule. -/
theorem check_complete {n : Nat} {Γ : List (Formula n)} {goal : Formula n}
    (d : SetTheory.Inductive.ZFC.Derivation Γ goal) : ∃ c : Certificate n, check c Γ goal = some d :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.check_complete d

/-- A successful refutation check certifies a closed native derivation of bottom. -/
theorem refutable_of_checkRefutation {c : Certificate 0} (h : checkRefutation c = true) :
    Provable .bot :=
  ⟨(check c [] .bot).get h⟩

/-- An accepted finite refutation certificate exists exactly when native ZFC derives bottom. -/
theorem exists_checkRefutation_iff :
    (∃ c : Certificate 0, checkRefutation c = true) ↔ Provable .bot :=
  ⟨fun ⟨_, h⟩ => refutable_of_checkRefutation h, fun ⟨d⟩ => by
    obtain ⟨c, hc⟩ := check_complete d
    exact ⟨c, by simp [checkRefutation, hc]⟩⟩

/-- A covering decoder for closed certificates supplies the existing natural-number scan
with exact coverage of closed native derivation objects. -/
def proofCoding (decodeCertificate : Nat → Option (Certificate 0))
    (covers : ∀ c, ∃ code, decodeCertificate code = some c) : ProofCoding where
  decode goal code := (decodeCertificate code).bind fun c => check c [] goal
  complete goal d := by
    obtain ⟨c, checked⟩ := check_complete d
    obtain ⟨code, decoded⟩ := covers c
    exact ⟨code, by simp [decoded, checked]⟩

end Silmaril.Logic.Halting.ZFC.Certificates
