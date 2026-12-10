module

public import Silmaril.Logic.Lem.Pattern.Optional.Thms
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

abbrev frag := (Data.fragment.sum Primitives.fragment).sum maybe.decl.fragment

def model : Model frag := (Data.model.sum Primitives.model).sum realized.model

def included : Includes model realized.model := ⟨Hom.right, rfl⟩

def resolver : Resolver model 0 where
  data := ⟨Hom.left.comp Hom.left, rfl⟩
  primitives := ⟨Hom.right.comp Hom.left, rfl⟩
  head? p := do
    let tag ← match p.root.val :: p.rest.map (·.val) with
      | ["Absent"] => some false
      | ["Present"] => some true
      | _ => none
    return maybe.head realized included (maybe.tracks realized _) tag fun
      | .bool => some (.bool false)
      | _ => none

/-- Compile parsed rows with Boolean literals or bound variables as bodies. -/
def run (rows : String) (input : Option Bool) : Result Bool := do
  let f ← Surface.parseFile s!"let demo = function {rows} end"
  let [⟨_, .value (.plain _ b)⟩] := f.decls | throw ⟨default, "expected a definition"⟩
  let .cases none arms := b.body.val | throw ⟨b.body.span, "expected a function"⟩
  let l : Locals 0 := [("", maybe.ty .bool)]
  let cs ← resolver.arms l (maybe.ty .bool) .bool (fun scope rhs => do
    match rhs.val with
    | .lit (.bool v) => return .bool v
    | .ident ⟨x, []⟩ =>
      let some i := scope.lookup x.val | throw ⟨x.span, "unknown variable"⟩
      let some v := (Linked.var i : Linked frag 0 _).check scope.ctx .bool
        | throw ⟨x.span, "expected bool"⟩
      return v
    | _ => throw ⟨rhs.span, "expected a Boolean literal or variable"⟩) arms
  let some t := compileTotal? resolver.data (.var 0) cs
    | throw ⟨b.body.span, "coverage unproved"⟩
  let x := match input with
    | none => maybe.emptyValue realized Fin.elim0 .bool
    | some v => maybe.wrap realized Fin.elim0 .bool v
  return t.eval model Fin.elim0 (Env.push (fun i => i.elim0) x)

end Silmaril.Logic.Lem.Pattern.Optional.Examples
