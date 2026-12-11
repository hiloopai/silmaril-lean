module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching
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
  fun {_ v} {_} {_ _ _} _ N =>
    ∃ old, (findGroup g Maybe.schema).map Subtype.val = some old ∧
      ∃ (h : (Maybe.group old).Realizes N.types) (c : v.frag.Const descriptionScheme),
        v.lookup Description.key = some ⟨_, c⟩ ∧ N.terms _ c = Description.meaning h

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

/-- The incoming operation is an obligation on the preceding model.
The equivalence also detects an incorrect incoming assignment. -/
def wrapperMeaning : Meaning wrappers :=
  fun {_ _} {f} {s d p} _ N => ∀ b : Wrapper f s d p,
    HEq (N.terms _ b.sym) (b.op.meaning N.types) ↔
      HEq ((N.reduct f.hom).terms _ (b.imports _ (catalogueSlot b.op))) (b.op.meaning N.types)

/-- All contracts that authorize this plan must agree with the same
model and the same operand trees. At least one applies by construction. -/
def Meaning.union {C D : Reconstruction.Whole.Contract} (l : Meaning C) (r : Meaning D) : Meaning (C.union D) :=
  fun {_ _} {f} {s d p} i N =>
    (∀ h : C f s d p i.plan, l ⟨i.plan, h, i.trees⟩ N) ∧
    (∀ h : D f s d p i.plan, r ⟨i.plan, h, i.trees⟩ N)

/-- This policy justifies the meaning of every authorized installation. -/
def Meaning.Valid {C : Reconstruction.Whole.Contract} (R : Meaning C) (P : InstallPolicy) : Prop :=
  ∀ {w v} {f : Extension w v} {s d p} (i : Reconstruction.Whole.Installation C f s d p), inputLaw P R i

/-- One choice of operand trees per scheduled installation works for
every initial contract and every admitted final interpretation. -/
def Justified {φ : Reconstruction.Whole.Profile} (A : Reconstruction.Whole.Alignment φ) (R : Meaning φ.install)
    {t reg w fs} (b : Build t reg w fs) (P : InstallPolicy) : Prop :=
  ∀ a ∈ CrossTarget.Scheduled.sites b.files,
    ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
      A.install x ∧ ∀ C (N : (linked b P C).Model), R x (N.val.reduct a.suffix.hom)

end Silmaril.Logic.Lem.Standard.Denotation.Whole
