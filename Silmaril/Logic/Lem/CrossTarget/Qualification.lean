module

public import Silmaril.Logic.Lem.CrossTarget.Availability
public import Silmaril.Logic.Lem.Standard.Defs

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

def classNotes (d : Standard.Linked t ss) : List Classes.Adapter.Note :=
  d.prepared.classes.readNotes (w := d.development.world) d.development.files.extension.rules_eq

def numericNotes (d : Standard.Linked t ss) : Numeric.Adapter.Constrained.Table :=
  d.prepared.qualifiedPart.readNotes (w := d.development.world) d.development.files.extension.rules_eq

/-- A monomorphic call can use an instance without adding any dictionary
parameters to its result. An ordinary binding can supply its other branch. -/
def qualifications (d : Standard.Linked t ss) : List (Key × Qualification) :=
  (classNotes d).filterMap (fun
    | .specification k (_, q) | .definition k q =>
      if q.needs.isEmpty then none else some (k, .value q)
    | _ => none) ++ (numericNotes d).map fun (k, q) => (k, .family q)

/-- At every known signature require the actual qualification and its
exact lowering. An absent branch-private name imposes no requirement. -/
def Retains (sig : Option Profile) (q : Option Qualification) (req : Qualification) : Prop :=
  sig.isSome → q = some req ∧ sig = some req.lower

instance (sig q req) : Decidable (Retains sig q req) := by
  unfold Retains
  infer_instance

def QualifiedMatch (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) : Prop :=
  ∀ p ∈ qualifications h ++ qualifications i,
    Retains (declared h.development p.1) ((qualifications h).lookup p.1) p.2 ∧
    Retains (declared i.development p.1) ((qualifications i).lookup p.1) p.2

def checkQualifications (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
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

end Silmaril.Logic.Lem.CrossTarget
