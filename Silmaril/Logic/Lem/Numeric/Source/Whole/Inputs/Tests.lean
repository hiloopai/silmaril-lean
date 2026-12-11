module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Example
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Whole.Inputs.Example
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Joint model and countermodel for a checked indexed import -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.InputExample
open scoped Shallow

theorem hol4 (V : HOL4.FromLem.Family.Supply) :
    Result (.inl rfl) (Development.Target.hol4 V) ∧ Failure (.inl rfl) (Development.Target.hol4 V) :=
  ⟨Proofs.works _ _ (HOL4.FromLem.Family.lower_modelExpansive V),
    Proofs.fails _ _ (HOL4.FromLem.Family.lower_modelExpansive V)⟩

theorem isabelle :
    Result (.inr rfl) Development.Target.isabelle ∧ Failure (.inr rfl) Development.Target.isabelle :=
  ⟨Proofs.works _ _ ToIsabelle.modelExpansive,
    Proofs.fails _ _ ToIsabelle.modelExpansive⟩

/-- Both whole-file callbacks choose these same three numeric jobs. -/
private theorem readInstalled {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) :
    let a := (seed ht).prepared
    ((CrossTarget.Scheduled.sites (batch ht).files).map fun x =>
      (pinnedReader a (x.through.rules_eq.symm.trans (batch ht).files.extension.rules_eq)
        (x.through.types_eq.symm.trans (batch ht).files.extension.types_eq) x.install).isSome) =
      [true, true, true] := by
  rcases ht with rfl | rfl <;> lem_rfl

/-- The Standard bundle handles the installations unchanged. Size two
passes the lower bound but selects the wrong symbol for this operand. -/
private theorem bundled {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) :
    let a := (seed ht).prepared
    let bundle := Reconstruction.Whole.Bundle.standard a
    let check := fun (pick : ∀ w, Meaning.Instances.Sizes w) =>
      ((Clients.reader a bundle.install 16 pick).files? (batch ht).files rfl rfl).isSome
    (check Meaning.Instances.inferSizes, check (fun _ _ _ _ => some (fun _ => 2))) = (true, false) := by
  rcases ht with rfl | rfl <;> lem_rfl

run_cmd do
  for n in [``Scheme.equations_iff, ``Scheme.comparison_iff, ``Scheme.comparison_at_iff, ``fresh_at, ``pinned_at,
      ``family_batch, ``family_reduct, ``Binding.reference_iff, ``forwarded_at, ``Matches.admitted, ``meaning_binding_iff,
      ``Matches.input, ``pinnedReader, ``justified, ``pinned_site, ``Clients.realizes, ``Clients.licensed,
      ``Clients.readerWith,
      ``coverage, ``issued, ``hol4, ``isabelle, ``readInstalled, ``bundled] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Whole.InputExample
