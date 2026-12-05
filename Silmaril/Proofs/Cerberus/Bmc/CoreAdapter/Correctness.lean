module

public import Silmaril.Cerberus.Bmc.CoreAdapter.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreAdapter

open Silmaril.Cerberus
open Bmc.CoreAdapter Bmc.CorePreexec Bmc.Preexec

variable {M : MemoryModel} {a bty sym σ : Type}

theorem dropCont_false (b : Body σ) (v : σ) : dropCont b v = false := by
  induction b <;> simp_all [dropCont]

theorem lower_sound (f : Facts M a bty sym σ) (p : Path) (e : Core.Expr M a bty sym)
    (b : Body σ) (h : lower f p e = .ok b) : Lowers f p e b := by
  cases hc : certify f p e with
  | error err => simp [lower, hc] at h
  | ok out =>
    have hb : out.val = b := by simpa [lower, hc] using h
    exact hb ▸ out.property

theorem lowerPreexec_sound (f : Facts M a bty sym σ) (e : Core.Expr M a bty sym)
    (deps : DependencyCandidates) (p : Preexecution σ) (h : lowerPreexec f e deps = .ok p) :
    ∃ b, Lowers f [] e b ∧ generate b deps = some p := by
  cases hb : lower f [] e with
  | error err => simp [lowerPreexec, hb] at h
  | ok b =>
    cases hg : generate b deps with
    | none => simp [lowerPreexec, hb, hg] at h
    | some out =>
      have hp : out = p := by simpa [lowerPreexec, hb, hg] using h
      exact ⟨b, lower_sound f [] e b hb, hp ▸ hg⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreAdapter
