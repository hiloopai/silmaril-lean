module

import Silmaril.Logic.Lem.Indreln.Positive.Seen.Link
meta import Lean.Util.CollectAxioms

/-! # A pinned installation that adds a fact strictly after all finite stages -/

namespace Silmaril.Logic.Lem.Indreln.Positive.Seen.Tests

open Core
variable (isa : Bool)

private theorem pinned :
    let d := Link.chain isa
    let z := (Link.last isa).val
    Nonempty (Development.adapted d).Model ∧
    ∃ x : Reconstruction.Whole.Installation _ z.install.extension z.scope z.decl z.pub,
      ∀ M : (Development.adapted d).Model,
        Source.Positive.meaning (Link.dialect isa) (target isa) x (M.val.reduct z.suffix.hom) := by
  obtain ⟨x, hx⟩ := Link.whole isa
  exact ⟨⟨Development.adaptedModel _⟩, x,
    Source.Positive.site_admitted (b := Link.chain isa) _ (Link.last isa).property x hx _⟩

private theorem beyond_finite (δ : TyEnv 0) :
    row true 0 ∉ atOmega isa δ 0 ∧
    (Link.exported isa).apply δ true (0 : Nat) = true ∧ (Link.exported isa).apply δ true (1 : Nat) = false := by
  refine ⟨(first_at_successor isa δ).1, (Link.exported_iff isa δ true 0).2 (.inr rfl), ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (Link.exported_iff isa δ true 1).1 h with bad | bad <;> cases bad

run_elab do
  for name in [``agrees, ``steps, ``monotone, ``source_least, ``finite_iff, ``omega_iff,
      ``successor, ``least_iff, ``first_at_successor, ``compiled_iff, ``hol4_iff, ``isabelle_iff,
      ``Link.chain, ``Link.key, ``Link.job_eq, ``Link.whole, ``Link.exported_eq, ``pinned, ``beyond_finite] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Positive.Seen.Tests
