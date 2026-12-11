module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.NumExtra.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Install
import Silmaril.Logic.Lem.Datatype.Source.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Declarations

/-! # Source and policy evidence for installed Num types, specifications and qualified values -/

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

private theorem descriptionStep {r w s l x ty pub} (back : PreservesDescription a.rules r)
    (hr : w.rules = some r) (i : CheckedInstallation w s ⟨l, .spec x none ty⟩ pub)
    (scope : s.path = ["Function_extra"]) (published : pub = Description.publication) :
    Description.Specifies s (.spec x none ty) ∧ w.lookup Description.key = none ∧
      Description.AtPlan a.groups i.world.frame := by
  subst pub
  exact Standard.Proofs.descriptionRule a (back _ _ _ _ _ _ scope (Datatype.Source.Whole.rule hr i.justified)) scope

/-- The actual policy must still require the Standard rule at this
publication. Forward inclusion alone cannot justify an opaque operation. -/
def descriptionReaderWith {r} (back : PreservesDescription a.rules r) (ref : ReferenceAt P Description.key) :
    InstallReaderAt (inputLaw P (descriptionMeaning a.groups)) (some r) a.types :=
  fun {w s d pub} hr _ i => match d, i with
  | ⟨_, .spec _ none _⟩, i =>
    if h : s.path = ["Function_extra"] ∧ pub = Description.publication ∧ (i.world.bodyAt Description.key).isNone then
      some ⟨by
        obtain ⟨spec, old, eq⟩ := descriptionStep a back hr i h.1 h.2.1
        exact ⟨⟨fun j => j.elim0, ⟨spec, h.2.1, old, Option.isNone_iff_eq_none.mp h.2.2, eq⟩,
          fun j => j.elim0⟩, description_valid ref _⟩⟩
    else none
  | _, _ => none

def descriptionReader (ref : ReferenceAt P Description.key) :
    InstallReaderAt (inputLaw P (descriptionMeaning a.groups)) (some a.rules) a.types :=
  descriptionReaderWith a (.refl _) ref

/-- Return the exact source template and its chosen incoming slots.
A different copy of the same scalar basis may have the same reference
values but different symbols in an open model. -/
def readWrapper? {w s d pub} (imports : Core.Hom Library.Adapter.fragment w.frag)
    (i : CheckedInstallation w s d pub) (fuel := 512) :
    Option {b : Wrapper i.extension s d pub // b.imports = imports} := do
  let .ok ⟨op, spec⟩ := Library.Adapter.checkSpec s.visible s.path fuel d | none
  if h : pub = op.publication ∧ (w.lookup op.key).isNone then
    let some ⟨sym, found⟩ := Classes.Link.qualified? i.world op.key ⟨op.scheme, []⟩ | none
    let some saved := checkStored i.world op.key (s := op.scheme) (op.body.map (imports.comp i.extension.hom)) | none
    return ⟨⟨op, spec, h.1, Option.isNone_iff_eq_none.mp h.2, imports, sym, found, saved.down⟩, rfl⟩
  else none

/-- Check the saved syntax against this component's original imports.
No backwards rule or designated input interpretation is needed. -/
def wrapperReaderWith {r} (inc : Component a.rules r a.types) (P : Development.InstallPolicy) (fuel := 512) :
    InstallReaderAt (inputLaw P wrapperMeaning) (some r) a.types :=
  fun hr hd i =>
    letI := Library.Scalar.types a.types
    (readWrapper? (libraryHereWith a inc hr hd).hom i fuel).map fun b =>
      ⟨b.val.installation, wrapper_valid P _⟩

def wrapperReader (P : Development.InstallPolicy) (fuel := 512) :
    InstallReaderAt (inputLaw P wrapperMeaning) (some a.rules) a.types :=
  wrapperReaderWith a (.refl _) P fuel

/-- Both laws are valid even if the first reader succeeds. -/
def specificationReaderWith {r} (inc : Component a.rules r a.types) (back : PreservesDescription a.rules r)
    (ref : ReferenceAt P Description.key) (fuel := 512) :
    InstallReaderAt (inputLaw P (Meaning.union wrapperMeaning (descriptionMeaning a.groups))) (some r) a.types :=
  unionReader (wrapperReaderWith a inc P fuel) (descriptionReaderWith a back ref)
    (fun _ _ _ _ => iff_of_true (wrapper_valid P _) (description_valid ref _))

def specificationReader (ref : ReferenceAt P Description.key) (fuel := 512) :
    InstallReaderAt (inputLaw P (Meaning.union wrapperMeaning (descriptionMeaning a.groups))) (some a.rules) a.types :=
  specificationReaderWith a (.refl _) (.refl _) ref fuel

/-- Use the class reader at the original header and ordered dictionaries.
The successful result identifies the actual addition and the written child. -/
def qualifiedReader (P : Development.InstallPolicy) (fuel := 256) :
    InstallReaderAt (inputLaw P (qualifiedMeaning a.classes)) (some a.rules) a.types :=
  fun hr hd i => (Classes.Reconstruction.Whole.install a.classes fuel hr hd i).map fun ⟨ok⟩ =>
    ⟨ok.elim fun x h => ⟨x, (qualified_iff P x).mpr h⟩⟩

/-- The two specification contracts and qualified values for one
prepared link. Pass this callback to a Whole expression reader. -/
def valueReader (ref : ReferenceAt P Description.key) (fuel := 512) :
    InstallReaderAt (inputLaw P (Meaning.union (Meaning.union wrapperMeaning (descriptionMeaning a.groups))
      (qualifiedMeaning a.classes))) (some a.rules) a.types :=
  unionReader (specificationReader a ref fuel) (qualifiedReader a P fuel)
    (fun _ h k _ => (specifications_not_qualified h k).elim)

end Silmaril.Logic.Lem.Standard.Denotation.Whole
