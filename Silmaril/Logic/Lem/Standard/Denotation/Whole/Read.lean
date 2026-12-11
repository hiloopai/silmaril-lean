module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Proofs.Logic.Lem.Standard.Declarations

/-! # Source and policy evidence for installed specifications and qualified values -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole
open Elaboration CrossTarget.Scheduled Library.Structural
open Reconstruction.Whole (InstallReaderAt)

variable {t : Surface.Target} (a : Prepared t) {P : Development.InstallPolicy}

/-- Whole's first successful reader chooses a plan and trees. If both
contracts authorize them, the other input law must follow as well. -/
def unionReader {S T : Reconstruction.Whole.Contract} {R : Meaning S} {Q : Meaning T}
    {r : Option Rules} {D : Core.TypeModel}
    (l : InstallReaderAt (inputLaw P R) r D) (m : InstallReaderAt (inputLaw P Q) r D)
    (overlap : ∀ {w v} {f : Extension w v} {s d p} (plan : Reconstruction.Whole.Plan d)
      (h : S f s d p plan) (k : T f s d p plan) (trees : plan.Trees w s),
      inputLaw P R ⟨plan, h, trees⟩ ↔ inputLaw P Q ⟨plan, k, trees⟩) :
    InstallReaderAt (inputLaw P (Meaning.union R Q)) r D :=
  fun hr hd i => (InstallReaderAt.union l m hr hd i).map fun ⟨h⟩ => ⟨by
    obtain ⟨_, ⟨x, rfl, ok⟩ | ⟨x, rfl, ok⟩⟩ := h
    · exact ⟨x.left, (union_iff _).mpr ⟨fun _ => ok, fun k => (overlap _ x.authorized k _).mp ok⟩⟩
    · exact ⟨x.right, (union_iff _).mpr ⟨fun k => (overlap _ k x.authorized _).mpr ok, fun _ => ok⟩⟩⟩

/-- Check the active header, actual publication and absence of a
definition. The Standard rule supplies the operation and exact layout. -/
def descriptionReader (ref : ReferenceAt P Description.key) :
    InstallReaderAt (inputLaw P (descriptionMeaning a.groups)) (some a.rules) a.types :=
  fun {w s d pub} hr _ i => match d, i with
  | ⟨_, .spec _ none _⟩, i =>
    if h : s.path = ["Function_extra"] ∧ pub = Description.publication ∧ (i.world.bodyAt Description.key).isNone then
      some ⟨by
        obtain ⟨spec, old, eq⟩ := Standard.Proofs.descriptionStep a hr i h.1 h.2.1
        exact ⟨⟨fun j => j.elim0, ⟨spec, h.2.1, old, Option.isNone_iff_eq_none.mp h.2.2, eq⟩,
          fun j => j.elim0⟩, description_valid ref _⟩⟩
    else none
  | _, _ => none

/-- Validate the exact saved template using the preceding world's
scalar basis. No printer string or final-world lookup is used. -/
def wrapperReader (P : Development.InstallPolicy) (fuel := 512) :
    InstallReaderAt (inputLaw P wrapperMeaning) (some a.rules) a.types :=
  fun {w s d pub} hr hd i => match d, i with
  | ⟨l, .spec x none ty⟩, i => do
    let .ok ⟨op, spec⟩ := Library.Adapter.checkSpec s.visible s.path fuel ⟨l, .spec x none ty⟩ | none
    if h : pub = op.publication ∧ (w.lookup op.key).isNone then
      let inc := letI := Library.Scalar.types a.types; (libraryHere a hr hd).hom
      let some ⟨sym, found⟩ := Classes.Link.qualified? i.world op.key ⟨op.scheme, []⟩ | none
      let some saved := checkStored i.world op.key (s := op.scheme) (op.body.map (inc.comp i.extension.hom)) | none
      let b : Wrapper i.extension s ⟨l, .spec x none ty⟩ pub :=
        ⟨op, spec, h.1, Option.isNone_iff_eq_none.mp h.2, inc, sym, found, saved.down⟩
      return ⟨⟨fun j => j.elim0, ⟨b⟩, fun j => j.elim0⟩, wrapper_valid P _⟩
    else none
  | _, _ => none

/-- Combine the two external-specification readers. Both laws are
valid for every authorized plan, even if the first reader succeeds. -/
def specificationReader (ref : ReferenceAt P Description.key) (fuel := 512) :
    InstallReaderAt (inputLaw P (Meaning.union wrapperMeaning (descriptionMeaning a.groups))) (some a.rules) a.types :=
  unionReader (wrapperReader a P fuel) (descriptionReader a ref)
    (fun _ _ _ _ => iff_of_true (wrapper_valid P _) (description_valid ref _))

/-- Use the class reader at the original header and ordered dictionaries.
The successful result identifies the actual addition and the written child. -/
def qualifiedReader (P : Development.InstallPolicy) (fuel := 256) :
    InstallReaderAt (inputLaw P (qualifiedMeaning a.classes)) (some a.rules) a.types :=
  fun {_ s d pub} hr hd i =>
    (Classes.Reconstruction.Whole.read? a.classes i.extension s d pub hr hd fuel).map fun ⟨_, b⟩ =>
      ⟨b.installation, (qualified_iff P _).mpr b.matches⟩

/-- The two specification contracts and qualified values for one
prepared link. Pass this callback to a Whole expression reader. -/
def valueReader (ref : ReferenceAt P Description.key) (fuel := 512) :
    InstallReaderAt (inputLaw P (Meaning.union (Meaning.union wrapperMeaning (descriptionMeaning a.groups))
      (qualifiedMeaning a.classes))) (some a.rules) a.types :=
  unionReader (specificationReader a ref fuel) (qualifiedReader a P fuel)
    (fun _ h k _ => (specifications_not_qualified h k).elim)

end Silmaril.Logic.Lem.Standard.Denotation.Whole
