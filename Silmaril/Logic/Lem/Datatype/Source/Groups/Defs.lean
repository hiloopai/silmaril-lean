module

public import Silmaril.Logic.Lem.Datatype.Source.Check
public import Silmaril.Logic.Lem.Datatype.Link.Defs

/-! # Linking a sequence of elaborated type groups -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype.Source
open Core
open Elaboration (Key Check)

abbrev Decls := List (List Surface.TypeDef)

def typeGroups (file : Surface.File) : List (List Surface.TypeDef) :=
  file.decls.filterMap fun d => match d.val with | .types ds => some ds | _ => none

/-- Each group is elaborated against exactly the environment exported by the preceding one. -/
inductive Groups (path : Key) : Env → List (List Surface.TypeDef) → Type where
  | nil {E} : Groups path E []
  | cons {E ds dss} (b : Batch path E ds) (tail : Groups path b.env dss) :
      Groups path E (ds :: dss)

def elaborateGroups (path : Key) (E : Env) :
    (dss : List (List Surface.TypeDef)) → Check (Groups path E dss)
  | [] => .ok .nil
  | ds :: dss => do
    let b ← elaborate path E ds
    return .cons b (← elaborateGroups path b.env dss)

namespace Groups

variable {path : Key}

def env {E : Env} {dss : Decls} : Groups path E dss → Env
  | .nil => E
  | .cons _ rest => rest.env

@[instance_reducible] def install {E : Env} {dss : Decls} (gs : Groups path E dss)
    (I : TypeModel) : TypeModel :=
  match gs with
  | .nil => I
  | .cons b rest => rest.install (b.checked.install I)

def Realizes {E : Env} {dss : Decls} (gs : Groups path E dss) (I : TypeModel) : Prop :=
  match gs with
  | .nil => True
  | .cons b rest => b.group.Realizes I ∧ rest.Realizes I

def fragment {E : Env} {dss : Decls} (gs : Groups path E dss) (base : Fragment) : Fragment :=
  match gs with
  | .nil => base
  | .cons b rest => b.group.fragment.sum (rest.fragment base)

variable {F : Fragment} {I : TypeModel}

def embedding {E : Env} {dss : Decls} (gs : Groups path E dss) : Hom F (gs.fragment F) :=
  match gs with
  | .nil => Hom.id F
  | .cons _ rest => rest.embedding.comp Hom.right

def model {E : Env} {dss : Decls} (gs : Groups path E dss) (h : gs.Realizes I)
    (M : @Model I F) : Model (gs.fragment F) :=
  match gs, h with
  | .nil, _ => M
  | .cons _ rest, e => e.1.model.sum (rest.model e.2 M)

/-- The returned symbol retains its scheme. Numeric arguments are supplied in
numeric-slot order and type arguments can be recovered by Core inference. -/
def entry? {E : Env} {dss : Decls} (gs : Groups path E dss) (op : Group.Operation)
    (ns : List Nat) (key : Key) : Option (Elaboration.Entry (gs.fragment F)) :=
  match gs with
  | .nil => none
  | .cons b rest =>
    let first := if e : (header path _ b.scope).lengths = ns.length then
        b.group.entry? (fun i => ns.get (i.cast e)) key op
      else none
    (first.map (Elaboration.Entry.map Hom.left)) <|>
      ((rest.entry? op ns key).map (Elaboration.Entry.map Hom.right))

end Groups
end Silmaril.Logic.Lem.Datatype.Source
