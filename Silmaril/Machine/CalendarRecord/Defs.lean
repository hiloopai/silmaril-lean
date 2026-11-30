module

public import Silmaril.Logic.Fragments.Institution.Thms
public import Silmaril.Numeric.DayIndex.Defs
public import Mathlib.CategoryTheory.Category.Preorder

/-! # Bounded calendar records

A profile names the locality and day-label convention and bounds the civil labels
available for queries. A signature exposes some of those labels. A record answers
for a particular source and exposed day. Its optional list distinguishes silence
from an explicit empty assignment, and permits several recorded labels on one day.
Negation denies support for a claim. Explicit non-assignment is a separate finding.
The language describes published records and declarations. Geometry and visibility
are outside its vocabulary.
-/

@[expose] public section

namespace Silmaril.Machine.CalendarRecord

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments
open Silmaril.Numeric (DayIndex)

universe u

inductive EvidenceKind where
  | publishedTable
  | authorityDeclaration
  deriving DecidableEq

structure Reference where
  url : String
  sha256 : Option String := none
  deriving DecidableEq

structure Source where
  authority : String
  version : String
  references : List Reference
  kind : EvidenceKind
  deriving DecidableEq

structure Profile where
  locality : String
  dayConvention : String
  firstDay : DayIndex
  lastDay : DayIndex

/-- The inclusive query bounds. Membership supplies no evidence of an assignment. -/
abbrev Profile.Day (p : Profile) := {d : DayIndex // p.firstDay ≤ d ∧ d ≤ p.lastDay}

def Profile.day? (p : Profile) (d : DayIndex) : Option p.Day :=
  if h : p.firstDay ≤ d ∧ d ≤ p.lastDay then some ⟨d, h⟩ else none

abbrev Signature (p : Profile) := Set p.Day

abbrev Signature.Observation {p : Profile} (S : Signature p) := {d : p.Day // d ∈ S}

variable {p : Profile} {S T : Signature p}

def Signature.include (h : S ⊆ T) (d : S.Observation) : T.Observation :=
  ⟨d.val, h d.property⟩

inductive Finding (Label : Type u) where
  | assignment (label : Label)
  | noAssignment

variable {Label : Type u}

/-- An absent record supports neither an assignment nor an explicit non-assignment. -/
def Finding.RecordedBy : Finding Label → Option (List Label) → Prop
  | .assignment label, some labels => label ∈ labels
  | .noAssignment, some labels => labels = []
  | _, none => False

instance [DecidableEq Label] (finding : Finding Label) (record : Option (List Label)) :
    Decidable (finding.RecordedBy record) := by
  cases finding <;> cases record <;> dsimp [Finding.RecordedBy] <;> infer_instance

structure Claim {p : Profile} (S : Signature p) (Label : Type u) where
  day : S.Observation
  finding : Finding Label

structure Atom {p : Profile} (S : Signature p) (Label : Type u) extends Claim S Label where
  source : Source

def Claim.translate (h : S ⊆ T) (c : Claim S Label) : Claim T Label :=
  ⟨Signature.include h c.day, c.finding⟩

def Atom.translate (h : S ⊆ T) (a : Atom S Label) : Atom T Label :=
  ⟨a.toClaim.translate h, a.source⟩

/-- Use `none` for no evidence and `some []` for explicit non-assignment. -/
abbrev Model {p : Profile} (S : Signature p) (Label : Type u) :=
  Source → S.Observation → Option (List Label)

def Model.reduct (h : S ⊆ T) (M : Model T Label) : Model S Label :=
  fun source d => M source (Signature.include h d)

def Model.Holds (M : Model S Label) (a : Atom S Label) : Prop :=
  a.finding.RecordedBy (M a.source a.day)

instance [DecidableEq Label] (M : Model S Label) (a : Atom S Label) :
    Decidable (M.Holds a) :=
  inferInstanceAs (Decidable (a.finding.RecordedBy (M a.source a.day)))

/-- A claim after forgetting the source means that at least one source records it. -/
def Model.forgetSource (M : Model S Label) (c : Claim S Label) : Prop :=
  ∃ source, M.Holds ⟨c, source⟩

/-- The shared fragment adds conjunction and negation to the sourced record atoms. -/
abbrev Sentence (S : Signature p) (Label : Type u) := ConjNeg (Atom S Label)

def Sentence.translate (h : S ⊆ T) (φ : Sentence S Label) : Sentence T Label :=
  φ.map (Atom.translate h)

def Sentence.Holds (M : Model S Label) (φ : Sentence S Label) : Prop :=
  φ.eval M.Holds

def recordRoom (S : Signature p) (Label : Type u) : Room.{u, u, u} :=
  ⟨Atom S Label, Cat.of (Discrete (Model S Label)), fun M a => M.as.Holds a⟩

def recordCorridor (Label : Type u) (h : S ⊆ T) : recordRoom S Label ⟶ recordRoom T Label :=
  ⟨Atom.translate h, Discrete.functor fun M => Discrete.mk (M.reduct h), fun _ _ => Iff.rfl⟩

end Silmaril.Machine.CalendarRecord
