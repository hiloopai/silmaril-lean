module

public import Silmaril.Logic.Lem.Datatype.Patterns.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Groups.Thms

/-! # Pattern operations for a sequence of type groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Groups
open Core

variable {path : Elaboration.Key} {I : TypeModel} {F T : Fragment} {N : Model T}
  {n : Nat}

def includes {E : Source.Env} {dss : Decls} (gs : Groups path E dss)
    (h : gs.Realizes I) (M : Model F) : Pattern.Includes (gs.model h M) M :=
  ⟨gs.embedding, gs.reduct h M⟩

variable [@Pattern.Observations I]

def resolver {E : Source.Env} {dss : Decls} (gs : Groups path E dss)
    (h : gs.Realizes I) (M : Model F) (f : Pattern.Includes N (gs.model h M))
    (R : Pattern.Resolver N n) (ctorKey fieldKey : Surface.Path → Option Elaboration.Key) :
    Pattern.Resolver N n :=
  match gs, h, f with
  | .nil, _, _ => R
  | .cons _ rest, e, m =>
    let left : Pattern.Includes N e.1.model :=
      ⟨Hom.left.comp m.hom, congrArg (Model.reduct Hom.left) m.agrees⟩
    let right : Pattern.Includes N (rest.model e.2 M) :=
      ⟨Hom.right.comp m.hom, congrArg (Model.reduct Hom.right) m.agrees⟩
    rest.resolver e.2 M right (Group.resolver left R ctorKey fieldKey) ctorKey fieldKey

end Silmaril.Logic.Lem.Datatype.Source.Groups
