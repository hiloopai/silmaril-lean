module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Classes
public import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
public import Silmaril.Logic.Lem.Standard.Denotation.Source.Thms

/-! # Whole Lem installations and policies on their fresh symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole
open Core Elaboration Development

/-- Intended semantics of a particular typed installation in a candidate
world. Its preceding interpretation is the reduct along the actual map.
An operation may depend on every written operand and instance. -/
abbrev Meaning (C : Reconstruction.Whole.Contract) :=
  ∀ {w v : World} {f : Extension w v} {s d p},
    Reconstruction.Whole.Installation C f s d p → Interpretation v.frag → Prop

open Development.Target VerifiedTargets in
/-- Check only primitive inputs. Earlier definitions inside the job are
recomputed for each input before applying any dependent primitive policy. -/
def inputLaw (P : InstallPolicy) {C : Reconstruction.Whole.Contract} (R : Meaning C) :
    Reconstruction.Whole.Contract.Law C :=
  fun {_ _} {f} {_ _ _} i => ∀ I : Interpretation (Imports f),
    installations P f (restore f I) → R i (restore f I)

/-- The policy preserves this named primitive at the prepared carriers.
No assumption on other entries, ordinary definitions or older terms. -/
def ReferenceAt (P : InstallPolicy) (k : Key) : Prop :=
  ∀ {u} (p : Primitives u) {s} (x : p.frag.Const s), p.names k = some ⟨s, x⟩ →
    ∀ M a, join M a ∈ (P p).admitted → u.types = M.types ∧ HEq (a s x) (p.reference s x)

/-- A view for the existing library and datatype export predicates. Keep both
lookup channels. Saved-body proofs refer to the designated runtime
and are deliberately omitted when changing the interpretation. -/
def interpreted (v : World) (N : Interpretation v.frag) : Frame :=
  {v.frame with types := N.types, runtime := N.terms, bodyAt := fun _ => none}

/-- Extra rules that publish THE on its original header must delegate
to the base rule. Other declarations may be shadowed. -/
def PreservesDescription (base r : Rules) : Prop :=
  ∀ w s l x ty v, s.path = ["Function_extra"] →
    let d : Surface.Decl := ⟨l, .spec x none ty⟩
    let pub := Library.Structural.Description.publication
    (r.declaration w s d pub v ∨ ∃ cs, r.declarationStep w s d pub v cs) →
      base.declaration w s d pub v ∨ ∃ cs, base.declarationStep w s d pub v cs

/-- No expression is written at this val. The header, exact Maybe
layout and mathematical operation are obligatory. Absence of an
original saved body distinguishes a primitive from a definition. -/
def description (g : Datatype.Adapter.Prepared) : Reconstruction.Whole.Contract :=
  fun {w v} _ s d pub _ =>
    Library.Structural.Description.Specifies s d.val ∧ pub = Library.Structural.Description.publication ∧
    w.lookup Library.Structural.Description.key = none ∧ v.bodyAt Library.Structural.Description.key = none ∧
    Library.Structural.Description.AtPlan g v.frame

open Library.Structural in
def descriptionMeaning (g : Datatype.Adapter.Prepared) : Meaning (description g) :=
  fun {_ v} {_} {_ _ _} _ N => Description.AtPlan g (interpreted v N)

/-- Lexical form of a catalogue certificate. Exact syntax is checked
before the next declaration, including the incoming symbol identity. -/
structure Wrapper {w v : World} (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  op : Library.Adapter.Symbol
  spec : Library.Adapter.SpecifiesExternal s.visible s.path op d.val
  published : pub = op.publication
  old : w.lookup op.key = none
  imports : Hom Library.Adapter.fragment w.frag
  sym : v.frag.Const op.scheme
  found : v.lookup op.key = some ⟨_, sym⟩
  syntaxEq : CrossTarget.Scheduled.Stored v op.key (s := op.scheme) (op.body.map (imports.comp f.hom))

def wrappers : Reconstruction.Whole.Contract := fun f s d pub _ => Nonempty (Wrapper f s d pub)

def Wrapper.installation {w v : World} {f : Extension w v} {s d pub} (b : Wrapper f s d pub) :
    Reconstruction.Whole.Installation wrappers f s d pub :=
  have out : (Reconstruction.Whole.operands d.val).length = 0 := by
    have h := b.spec
    generalize d.val = src at h ⊢
    cases h; rfl
  ⟨fun i => (Fin.cast out i).elim0, ⟨b⟩, fun i => (Fin.cast out i).elim0⟩

/-- The incoming operation is an obligation on the preceding model.
The equivalence also detects an incorrect incoming assignment. -/
def wrapperMeaning : Meaning wrappers :=
  fun {_ _} {f} {s d p} _ N => ∀ b : Wrapper f s d p,
    let slot := (N.reduct f.hom).terms _ (b.imports _ (catalogueSlot b.op))
    N.terms _ b.sym = slot ∧ (HEq (N.terms _ b.sym) (b.op.meaning N.types) ↔ HEq slot (b.op.meaning N.types))

section
open Classes.Reconstruction.Whole
open Reconstruction.Expression (Handler Realizes)
variable {t : Surface.Target} {r : Rules} {D : TypeModel}
    (inc : Component (Classes.Adapter.rules t) r D) (E : Classes.Reconstruction.Whole.Profile r D)

/-- The new symbol at every dictionary argument, and the exact written
operand at every assignment of its lexical variables. -/
def qualifiedEquations {w v : World} {f : Extension w v} {s d p}
    {x : Header inc f s d p} (b : Classes.Reconstruction.Whole.Body E x)
    (N : Interpretation v.frag) (c : v.frag.Const x.q.lower) (δ : TyEnv x.sig.params.length)
    (μ : Handler (x.expr E).forms (@Reconstruction.Expression.Site.Value _ N.types δ)) : Prop :=
  letI := N.types
  let M := N.terms.reduct f.hom
  (∀ xs : Env δ (x.q.domains Ty.param), Curried.uncurry δ _ x.sig.result (N.terms _ c δ) xs =
    b.result.tree.denote M δ μ (Classes.Reconstruction.Linked.namedValues x.q xs)) ∧
  (b.focus.body.tree.emit (x.expr E).code).eval M δ = b.focus.body.tree.denote M δ μ

/-- With an extended profile the client supplies the source operations
and their realization at the preceding model. This check only involves
the lowering of expression forms, never the newly defined symbol. -/
def qualifiedMeaningWith : Meaning (contractWith inc E) :=
  fun {w v} {f} {s d p} i N =>
    letI := N.types
    let M := N.terms.reduct f.hom
    lawWith inc E i ∧
    ∀ (x : Header inc f s d p) (b : Classes.Reconstruction.Whole.Body E x),
      i = b.installation → ∃ c, v.lookup x.key = some ⟨x.q.lower, c⟩ ∧ (
        M.reduct w.data = Data.model → M.reduct w.lists = Lists.model →
        ∀ δ μ, Realizes M δ (x.expr E).code (x.expr E).ready μ → qualifiedEquations inc E b N c δ μ)

/-- For the separate and grouped class rules the independent operation
meanings need only the preceding data and list laws. -/
def qualifiedMeaning : Meaning (contract inc) :=
  fun {w v} {f} {s d p} i N =>
    letI := N.types
    let M := N.terms.reduct f.hom
    law inc i ∧
    ∀ (x : Header inc f s d p) (b : Classes.Reconstruction.Whole.Body (classes inc) x),
      i = b.installation → ∃ c, v.lookup x.key = some ⟨x.q.lower, c⟩ ∧ (
        M.reduct w.data = Data.model → M.reduct w.lists = Lists.model →
        ∀ δ, qualifiedEquations inc (classes inc) b N c δ (meaning inc x.on x.types s.visible M δ))

end

/-- All contracts that authorize this plan must agree with the same
model and the same operand trees. At least one applies by construction. -/
def Meaning.union {C D : Reconstruction.Whole.Contract} (l : Meaning C) (r : Meaning D) : Meaning (C.union D) :=
  fun {_ _} {f} {s d p} i N =>
    (∀ h : C f s d p i.plan, l ⟨i.plan, h, i.trees⟩ N) ∧
    (∀ h : D f s d p i.plan, r ⟨i.plan, h, i.trees⟩ N)

/-- This policy justifies the meaning of every authorized installation. -/
def Meaning.Valid {C : Reconstruction.Whole.Contract} (R : Meaning C) (P : InstallPolicy) : Prop :=
  ∀ {w v} {f : Extension w v} {s d p} (i : Reconstruction.Whole.Installation C f s d p), inputLaw P R i

/-- Preserve the expression reader and conjoin both installation
checks on the very same plan and operand trees. -/
def withInputLaw {φ : Reconstruction.Whole.Profile} (A : Reconstruction.Whole.Alignment φ)
    (R : Meaning φ.install) (P : InstallPolicy) : Reconstruction.Whole.Alignment φ :=
  { A with install := fun i => A.install i ∧ inputLaw P R i }

/-- One choice of operand trees per scheduled installation works for
every initial contract and every admitted final interpretation. -/
def Justified {φ : Reconstruction.Whole.Profile} (A : Reconstruction.Whole.Alignment φ) (R : Meaning φ.install)
    {t reg w fs} (b : Build t reg w fs) (P : InstallPolicy) : Prop :=
  ∀ a ∈ CrossTarget.Scheduled.sites b.files,
    ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
      A.install x ∧ ∀ C (N : (linked b P C).Model), R x (N.val.reduct a.suffix.hom)

/-- Keep the Whole datatype contract. Test its constructor laws in
the candidate, using exactly the original scope and declaration. -/
def datatypeMeaning (g : Datatype.Adapter.Prepared) : Meaning (Reconstruction.Whole.Datatypes.contract g) :=
  fun {w v} {_} {s d p} _ N => Datatype.Adapter.Declaration g w.frame s d p (interpreted v N)

/-- Keys for an unsized group must come from this job and cannot be
defined wrappers. A sized or indexed family needs a separate law for
its full operator inclusion. -/
def namedConstructors {g s ds} (w v : World) : Datatype.Adapter.Assigned g s ds → Prop
  | .regular a =>
    let S := Datatype.Adapter.schema a.batch
    S.header.lengths = 0 ∧ ∀ i c x, (S.group.body i).constructorName c = some x →
      let k := S.header.modulePath ++ [x]
      w.lookup k = none ∧ v.bodyAt k = none
  | .nested a => ∀ c, w.lookup (a.original.key c) = none ∧ v.bodyAt (a.original.key c) = none
  | .indexed _ => False

end Silmaril.Logic.Lem.Standard.Denotation.Whole
