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

private def readings {t fs} (p : Standard.Prepared t) (b : Elaboration.DevelopmentWith p.rules p.types fs)
    (hint : Nat) : Bool × Bool :=
  let bundle := Reconstruction.Whole.Bundle.standard p
  let check := fun (pick : ∀ w, Meaning.Instances.Sizes w) =>
    ((Clients.reader p bundle.install 16 pick).files? b.files rfl rfl).isSome
  (check Meaning.Instances.inferSizes, check (fun _ _ _ _ => some (fun _ => hint)))

/-- Size two passes the lower bound but selects the wrong symbol for this operand. -/
private theorem bundled {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) :
    readings (seed ht).prepared (batch ht) 2 = (true, false) := by
  rcases ht with rfl | rfl <;> lem_rfl

-- Give the same client its width through a separate signature.
private def signed := lib.append (lem_files% ["use.lem" => "import Size
module N = Size
let copy xs = N.head xs
val sample : vector bool (0 + 1) -> bool
let sample = copy"])

private def signedLink {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) :=
  signed.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem signedClient {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) :
    readings (signedLink ht).prepared (signedLink ht).development 2 = (true, false) := by
  rcases ht with rfl | rfl <;> lem_rfl

namespace BasicType

-- Lines 35 and 45 of tests/ident_backend/basic_type.lem. The annotation
-- and the family substitution must agree even under the size argument binder.
private def files := lem_files% ["basic_type.lem" => "let test11 ( x : vector bool ''a) = x
let test16 (x : vector bool 8 ) = (test11 x) "]

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)
private def linked := files.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem matched : readings (linked ht).prepared (linked ht).development 7 = (true, false) := by
  rcases ht with rfl | rfl <;> lem_rfl

-- Use explicit vector carriers to compute the functions on arbitrary inputs.
private def small := files.link _ _ (Numeric.Adapter.adapter t .unit).hooks
  (by rcases ht with rfl | rfl <;> lem_rfl)
private abbrev identityProfile : FamilyProfile := ⟨0, 1, ⟨[], .arr arg arg⟩⟩
private def poly := (Shallow.family? (small ht).development ["Basic_type", "test11"] identityProfile).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
private abbrev eight : Core.Scheme := ⟨0, .arr (Vector.vec .bool 8) (Vector.vec .bool 8)⟩
private def mono := (Shallow.value? (small ht).development ["Basic_type", "test16"] eight).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem family (n : Nat) (x : Fin n → Bool) :
    (poly ht).apply (fun _ => n) (by simp [Satisfies]) Fin.elim0 x = x := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem atEight (x : Fin 8 → Bool) : (mono ht).apply Fin.elim0 x = x := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem saved : ((small ht).development.world.bodyAt (mono ht).key).isSome := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem hol4 (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) (x : Fin 8 → Bool) :
    (mono (.inl rfl)).readHOL4 (saved (.inl rfl)) V stem Fin.elim0 x = x :=
  (congrFun ((mono (.inl rfl)).readHOL4_eq ..) x).trans (atEight (.inl rfl) x)

private theorem isabelle (x : Fin 8 → Bool) :
    (mono (.inr rfl)).readIsabelle (saved (.inr rfl)) Fin.elim0 x = x :=
  (congrFun ((mono (.inr rfl)).readIsabelle_eq ..) x).trans (atEight (.inr rfl) x)

end BasicType

run_cmd do
  for n in [``Scheme.equations_iff, ``Scheme.comparison_iff, ``Scheme.comparison_at_iff, ``fresh_at, ``pinned_at,
      ``family_batch, ``family_reduct, ``Binding.reference_iff, ``forwarded_at, ``Matches.admitted, ``meaning_binding_iff,
      ``Matches.input, ``pinnedReader, ``justified, ``pinned_site, ``Clients.realizes, ``Clients.licensed,
      ``Clients.readerWith,
      ``coverage, ``issued, ``hol4, ``isabelle, ``readInstalled, ``bundled, ``signedClient,
      ``Datatype.Template.lengthArgs_eq, ``BasicType.matched, ``BasicType.family, ``BasicType.atEight,
      ``BasicType.hol4, ``BasicType.isabelle] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Whole.InputExample
