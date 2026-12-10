module

public import Silmaril.Logic.Lem.Pattern.Optional.Thms
public import Silmaril.Logic.Lem.Pattern.Expression.Check
public import Silmaril.Logic.Lem.Surface.Thms

/-! # Nested matches on a generated Core datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Optional.Examples

open Core

abbrev maybe : Optional := ⟨["Demo"], "maybe", "Absent", "Present"⟩

def checked := maybe.decl.check?.get (by decide)

local instance types : TypeModel := maybe.decl.install checked.base TypeModel.unit

theorem realized : maybe.decl.Realizes types :=
  maybe.decl.realizes_install checked.base TypeModel.unit

local instance observations : Observations := maybe.observations realized inferInstance

abbrev frag := (Data.fragment.sum Primitives.fragment).sum (Lists.fragment.sum maybe.decl.fragment)

def model : Model frag := (Data.model.sum Primitives.model).sum (Lists.model.sum realized.model)

def included : Includes model realized.model := ⟨Hom.right.comp Hom.right, rfl⟩

def lists : Includes model Lists.model := ⟨Hom.left.comp Hom.right, rfl⟩

def data : Includes model Data.model := ⟨Hom.left.comp Hom.left, rfl⟩

def primitives : Includes model Primitives.model := ⟨Hom.right.comp Hom.left, rfl⟩

def names : Elaboration.Namespace :=
  let m := Elaboration.Namespace.mk ["Demo"]
    [("Absent", ["Demo", "Absent"]), ("Present", ["Demo", "Present"])] []
  (Elaboration.Namespace.mk [] [] [("Demo", m)]).overlay m

def tag? : Elaboration.Key → Option Bool
  | ["Demo", "Absent"] => some false
  | ["Demo", "Present"] => some true
  | _ => none

def resolver : Resolver model 0 where
  data := data
  primitives := primitives
  head? p := do
    let key ← (names.resolve p.root.span (Elaboration.components p)).toOption
    return maybe.head realized included (maybe.tracks realized _) (← tag? key.val)
      fun a => some (defaultTerm data lists primitives a)

/-- Use the same canonical constructor identities in terms and patterns. -/
def context : Expression.Context (O := observations) model 0 where
  resolver := resolver
  lists := lists
  ns := names
  lookup key := do
    let tag ← tag? key
    let i : maybe.decl.Index := if tag then 1 else 0
    return ⟨_, included.hom _ (Datatype.Decl.Sym.ctor i)⟩

def check (source : String) (a : Ty 0) : Result (Closed frag a) := do
  let f ← Surface.parseFile source
  let [⟨_, .value (.plain _ b)⟩] := f.decls | throw ⟨default, "expected a definition"⟩
  return (← context.binding 64 b a).2

def run (rows : String) (input : Option Bool) : Result Bool := do
  let t ← check s!"let demo = function {rows} end" (.arr (maybe.ty .bool) .bool)
  let x := match input with
    | none => maybe.emptyValue realized Fin.elim0 .bool
    | some v => maybe.wrap realized Fin.elim0 .bool v
  return t.value model Fin.elim0 x

def eval (source : String) : Result Bool := do
  return (← check source .bool).value model Fin.elim0

end Silmaril.Logic.Lem.Pattern.Optional.Examples
