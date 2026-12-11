module

public import Silmaril.Logic.Lem.Datatype.Source.Types.Check
public import Silmaril.Logic.Lem.Indreln.Source.Defs

/-! # Form relation signatures and local annotations in an earlier datatype environment -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Datatype.Source (Profile Forms)

def typeParameters (ps : List String) : Profile :=
  ⟨ps.map (fun _ => .ty), ps, []⟩

/-- All open parameters of a relation are type parameters. Earlier
aliases can still specialize a numeric parameter to a closed length. -/
def Types.datatypes (e : Datatype.Source.Env) : Types where
  forms ps node a :=
    ∃ t : (typeParameters ps).Ty, Forms e (typeParameters ps) node (.ty t) ∧ t.erase Fin.elim0 = a
  lower ps fuel x := do
    let ⟨t, h⟩ ← Datatype.Source.lowerType e (typeParameters ps) x fuel
    return ⟨t.erase Fin.elim0, t, h, rfl⟩

def Environment.withTypes (E : Environment) (e : Datatype.Source.Env) : Environment :=
  {E with types := .datatypes e
          typeNames := (e.visible.filterMap fun (path, _) =>
            match path with | [name] => some name | _ => none) ++ E.typeNames}

end Silmaril.Logic.Lem.Indreln.Source
