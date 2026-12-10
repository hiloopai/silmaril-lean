module

public import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
public import Silmaril.Logic.Lem.CrossTarget.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Examples

/-! # Target-specific definitions can change validity in the two prover rooms -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Examples

/-- Kernel replay of the exact Lem text, both selections and the strict check. -/
theorem linked : ∃ d, linkSources sources true = .ok d ∧
    observations d.hol = [(["Branch", "probe"], true), (["Branch", "stable"], true)] ∧
    observations d.isa = [(["Branch", "probe"], false), (["Branch", "stable"], true)] :=
  Proofs.linked

/-- Equal canonical key and scheme, different designated runtime values. -/
theorem flag : ∃ d, linkSources sources true = .ok d ∧
    ∃ (h : Shallow.Value d.hol.development ["Branch", "flag"] ⟨0, .bool⟩)
      (i : Shallow.Value d.isa.development ["Branch", "flag"] ⟨0, .bool⟩),
      h.key = ["Branch", "flag"] ∧ i.key = h.key ∧
        h.apply Fin.elim0 = true ∧ i.apply Fin.elim0 = false := Proofs.flag

theorem different : ∃ d, linkSources sources true = .ok d ∧
    ∃ p q, Development.named d.hol.development ["Branch", "probe"] = some p ∧
      Development.named d.isa.development ["Branch", "probe"] = some q ∧
      (∀ V, ((Development.hol4 V).I.obj d.hol.signature).Entails ∅ (HOL4.FromLem.Family.sentence V p)) ∧
      ¬ (Development.isabelle.I.obj d.isa.signature).Entails ∅ (ToIsabelle.translate q) := by
  obtain ⟨d, ok, h, i⟩ := linked
  obtain ⟨p, q, hp, hq, hol, isa⟩ := d.named (k := ["Branch", "probe"])
    (x := true) (y := false) (by rw [h]; rfl) (by rw [i]; rfl)
  exact ⟨d, ok, p, q, hp, hq, fun V => (hol V).mpr rfl, fun v => Bool.noConfusion (isa.mp v)⟩

theorem stable : ∃ d, linkSources sources true = .ok d ∧
    ∃ p q, Development.named d.hol.development ["Branch", "stable"] = some p ∧
      Development.named d.isa.development ["Branch", "stable"] = some q ∧
      (∀ V, ((Development.hol4 V).I.obj d.hol.signature).Entails ∅ (HOL4.FromLem.Family.sentence V p)) ∧
      (Development.isabelle.I.obj d.isa.signature).Entails ∅ (ToIsabelle.translate q) := by
  obtain ⟨d, ok, h, i⟩ := linked
  obtain ⟨p, q, hp, hq, hol, isa⟩ := d.named (k := ["Branch", "stable"])
    (x := true) (y := true) (by rw [h]; rfl) (by rw [i]; rfl)
  exact ⟨d, ok, p, q, hp, hq, fun V => (hol V).mpr rfl, isa.mpr rfl⟩

/-- These different original claims pass the two beta comparisons.
The shared conditional has its intrinsic interpretation on both targets. -/
theorem checked :
    ∃ d, linkSources shared true = .ok d ∧
    ∃ a ∈ d.hol.development.claims, ∃ b ∈ d.isa.development.claims,
      a.key = ["Common", "left"] ∧ b.key = ["Common", "right"] ∧ a.run = b.run :=
  Proofs.Common.checked

end Silmaril.Logic.Lem.CrossTarget.Examples
