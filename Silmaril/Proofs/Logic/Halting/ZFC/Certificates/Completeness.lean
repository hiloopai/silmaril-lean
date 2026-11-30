module

public import Silmaril.Logic.Halting.ZFC.Certificates.Defs

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates

open Silmaril.Logic.SetTheory.Inductive
open Silmaril.Logic.Halting.ZFC.Certificates

private theorem schemaCoverage {k : Nat} {p : Named.Formula (Fin k)} (h : ZF.Schema p) :
    ∃ c : SchemaCertificate k, c.check = some ⟨p, h⟩ := by
  cases h with
  | ext x y z h => exact ⟨.ext x y z, by simp [SchemaCertificate.check, h]⟩
  | rep x y z w p h => exact ⟨.rep x y z w p, by simp [SchemaCertificate.check, h]⟩
  | sep x y z p h hy hz => exact ⟨.sep x y z p, by simp [SchemaCertificate.check, h, hy, hz]⟩
  | nul x y h => exact ⟨.nul x y, by simp [SchemaCertificate.check, h]⟩
  | pow x y z w h => exact ⟨.pow x y z w, by simp [SchemaCertificate.check, h]⟩
  | pair x y z w hx hy => exact ⟨.pair x y z w, by simp [SchemaCertificate.check, hx, hy]⟩
  | union x y z w h => exact ⟨.union x y z w, by simp [SchemaCertificate.check, h]⟩
  | reg x y z h => exact ⟨.reg x y z, by simp [SchemaCertificate.check, h]⟩
  | inf x y z w h => exact ⟨.inf x y z w, by simp [SchemaCertificate.check, h]⟩

private theorem axiomCoverage {n : Nat} {goal : Formula n} (h : ZFC.axiomFamily n goal) :
    ∃ c : AxiomCertificate n, c.check goal = some ⟨h⟩ := by
  rcases h with ⟨k, p, σ, hp, hs⟩ | ⟨x, hx⟩
  · obtain ⟨schema, checked⟩ := schemaCoverage hp
    have getAssignment : (Vector.ofFn σ).get = σ := by
      funext i
      change (Vector.ofFn σ)[i.val] = σ i
      simp
    refine ⟨.zf k schema (Vector.ofFn σ), ?_⟩
    simp [AxiomCertificate.check, checked, getAssignment, hs]
  · exact ⟨.choice x, by simp [AxiomCertificate.check, hx]⟩

/-- Every native derivation can be recovered exactly by checking a finite certificate. -/
theorem check_complete {n : Nat} {Γ : List (Formula n)} {goal : Formula n}
    (d : ZFC.Derivation Γ goal) : ∃ c : Certificate n, check c Γ goal = some d := by
  induction d with
  | hyp h => exact ⟨.hyp, by simp [check, h]⟩
  | ax h =>
    obtain ⟨a, ha⟩ := axiomCoverage h
    exact ⟨.ax a, by simp [check, ha]⟩
  | impI _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.impI c, by simp [check, hc]⟩
  | @impE _ _ p _ _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨.impE p c c', by simp [check, hc, hc']⟩
  | botE _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.botE c, by simp [check, hc]⟩
  | negI _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.negI c, by simp [check, hc]⟩
  | @negE _ _ p _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨.negE p c c', by simp [check, hc, hc']⟩
  | dne _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.dne c, by simp [check, hc]⟩
  | conjI _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨.conjI c c', by simp [check, hc, hc']⟩
  | @conjL _ _ _ q _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.conjL q c, by simp [check, hc]⟩
  | @conjR _ _ p _ _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.conjR p c, by simp [check, hc]⟩
  | disjL _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.disjL c, by simp [check, hc]⟩
  | disjR _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.disjR c, by simp [check, hc]⟩
  | @disjE _ _ p q _ _ _ _ ih ih' ih'' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    obtain ⟨c'', hc''⟩ := ih''
    exact ⟨.disjE p q c c' c'', by simp [check, hc, hc', hc'']⟩
  | iffI _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨.iffI c c', by simp [check, hc, hc']⟩
  | iffL _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.iffL c, by simp [check, hc]⟩
  | iffR _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.iffR c, by simp [check, hc]⟩
  | allI _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.allI c, by simp [check, hc]⟩
  | @allE _ _ p t _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.allE p t c, by simp [check, hc, checkConclusion]⟩
  | exI t _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.exI t c, by simp [check, hc]⟩
  | @exE _ _ p _ _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨.exE p c c', by simp [check, hc, hc']⟩
  | eqRefl t => exact ⟨.eqRefl t, by simp [check, checkConclusion]⟩
  | eqSub p x y _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨.eqSub p x y c c', by simp [check, hc, hc', checkConclusion]⟩

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates
