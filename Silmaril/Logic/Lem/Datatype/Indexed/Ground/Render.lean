module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Check

/-! # Restricted Lem text export of a generated variant group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground
open Core

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun a => a.isAlphanum || a == '_')

/-- Only local generated heads and built-in types. External heads need
lexical resolution and possibly interleaved type and numeric arguments. -/
def renderType (H : Header) : Ty 0 → Option String
  | .param i => i.elim0
  | .bool => some "bool"
  | .nat => some "nat"
  | .list a => do return "list (" ++ (← renderType H a) ++ ")"
  | .prod a b => do return "(" ++ (← renderType H a) ++ " * " ++ (← renderType H b) ++ ")"
  | .arr a b => do return "(" ++ (← renderType H a) ++ " -> " ++ (← renderType H b) ++ ")"
  | .named p _ _ => do
    guard (p.arity == 0 && p.numArity == 0 && p.modulePath == H.modulePath && H.names.contains p.name)
    return p.name

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {P : Plan heads} {L : Labels G heads}

/-- Produce candidate Lem text. Reparse, link and check the exact schema
before using its semantics. -/
def Checked.render (C : Checked P L) : Option String := do
  let g := C.fields.group
  let members ← (List.finRange P.names.length).mapM fun k => do
    let name := P.names.get k
    guard (identifier name)
    let branches ← (List.finRange (g.body k).count).mapM fun c => do
      let label ← (g.body k).constructorName c
      guard (identifier label)
      let fields ← (List.ofFn (g.args Fin.elim0 k c)).mapM (renderType P.header)
      return if fields.isEmpty then label else label ++ " of " ++ String.intercalate " * " fields
    return name ++ " = " ++ String.intercalate " | " branches
  return "type " ++ String.intercalate "\nand " members ++ "\n"

end Silmaril.Logic.Lem.Datatype.Indexed.Ground
