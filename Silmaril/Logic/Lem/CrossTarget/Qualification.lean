module

public import Silmaril.Logic.Lem.CrossTarget.Availability
public import Silmaril.Logic.Lem.CrossTarget.Spine

/-! # Lem signatures before insertion of dictionary parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

/-- The two existing adapters freeze canonical class identities, parameter
indices and constraint order before lowering to executable arguments. -/
inductive Qualification where
  | value (q : Classes.Qualified)
  | family (q : Numeric.Adapter.Constrained.Signature)
  deriving DecidableEq

def Qualification.lower : Qualification → Profile
  | .value q => .value q.lower
  | .family q => .family q.lower.profile

def Qualification.plain : Qualification → Profile
  | .value q => .value q.plain
  | .family q => .family q.plain.profile

variable {ss : Sources} {t : Surface.Target}

namespace Spine

def classNotes (d : Spine t ss) : List Classes.Adapter.Note :=
  d.classes.readNotes (w := d.development.world) d.development.files.extension.rules_eq

def numericNotes (d : Spine t ss) : Numeric.Adapter.Constrained.Table :=
  d.qualifiedPart.readNotes (w := d.development.world) d.development.files.extension.rules_eq

/-- A monomorphic call can use an instance without adding any dictionary
parameters to its result. An ordinary binding can supply its other branch. -/
def qualifications (d : Spine t ss) : List (Key × Qualification) :=
  (classNotes d).filterMap (fun
    | .specification k (_, q) | .definition k q =>
      if q.needs.isEmpty then none else some (k, .value q)
    | _ => none) ++ (numericNotes d).map fun (k, q) => (k, .family q)

end Spine

abbrev classNotes (d : Standard.Linked t ss) := Spine.classNotes (Spine.standard d)
abbrev numericNotes (d : Standard.Linked t ss) := Spine.numericNotes (Spine.standard d)
abbrev qualifications (d : Standard.Linked t ss) := Spine.qualifications (Spine.standard d)

/-- At every known signature require the actual qualification and its
exact lowering. An absent branch-private name imposes no requirement. -/
def Retains (sig : Option Profile) (q : Option Qualification) (req : Qualification) : Prop :=
  sig.isSome → q = some req ∧ sig = some req.lower

instance (sig q req) : Decidable (Retains sig q req) := by
  unfold Retains
  infer_instance

namespace Spine

def QualifiedMatch (h : Spine .hol ss) (i : Spine .isabelle ss) : Prop :=
  ∀ p ∈ qualifications h ++ qualifications i,
    Retains (declared h.development p.1) ((qualifications h).lookup p.1) p.2 ∧
    Retains (declared i.development p.1) ((qualifications i).lookup p.1) p.2

def checkQualifications (h : Spine .hol ss) (i : Spine .isabelle ss)
    (sites : List Site) : Check (PLift (QualifiedMatch h i)) :=
  let hs := qualifications h
  let is := qualifications i
  checkAll (fun p : Key × Qualification =>
    if ok : Retains (declared h.development p.1) (hs.lookup p.1) p.2 ∧
        Retains (declared i.development p.1) (is.lookup p.1) p.2 then .ok ⟨ok⟩
    else
      let loc := (sites.reverse.find? (·.key == p.1)).map Site.span
      reject (loc.getD default) s!"incompatible class constraints or dictionary signature for {repr p.1}")
    (hs ++ is)

end Spine

abbrev QualifiedMatch (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.QualifiedMatch (Spine.standard h) (Spine.standard i)

abbrev checkQualifications (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.checkQualifications (Spine.standard h) (Spine.standard i)

end Silmaril.Logic.Lem.CrossTarget
