module

public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs

/-! # Ordering tokens through the common file linker -/

namespace Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Tests
open Core Elaboration

-- The empty argument vectors are extensionally equal to Fin.elim0.
private abbrev ctorScheme : Scheme := ⟨0, .named head (fun _ => 0) Ty.param⟩

example (w : World) (o : Ordering) (b : Body w.frag ctorScheme) :
    (symbol (w.extend (constructorKey o) ctorScheme b) o).isSome = true := by cases o <;> rfl

private def run (text : String) (file := "basic_classes.lem") (t := Surface.Target.hol) :
    Check (List Bool) := do
  let fs ← parseSources [(file, text)]
  match Datatype.Adapter.prepare t .unit fs with
  | .error e => .error e
  | .ok P =>
    let a := ((OrderingTokens.adapter t P.types).combine (P.adapter t) rfl).combine
      (Linker.adapter t P.types) rfl
    (linkFilesWith _ P.types a.hooks fs).map fun b =>
      [Ordering.lt, .eq, .gt].map fun o => (b.world.inlineAt (constructorKey o)).isSome

/-- Exercise the two policies of `linked` on the original ordering block. -/
public def checkBlock (text : String) : Check Bool := do
  let fs ← parseSources [("basic_classes.lem", text)]
  match Datatype.Adapter.prepare .hol .unit fs with
  | .error e => .error e
  | .ok P =>
    let a := (OrderingTokens.adapter .hol P.types).combine (P.adapter .hol) rfl
    (linkFilesWith _ P.types a.hooks fs).map fun b =>
      b.files.extension.replaced == [Ordering.lt, .eq, .gt].map constructorKey

/-- The five absent defaults refer to the preceding ordering type. -/
public def checkDefaults (t : Surface.Target) (text : String) : Check Bool := do
  let fs ← parseSources [("basic_classes.lem", text)]
  (Datatype.Adapter.prepare t .unit fs).bind fun P =>
    let sites := (OrderingTokens.adapter t P.types).combine (P.adapter t) rfl
    let terms := (Unavailable.adapter t P.types).combine (Linker.adapter t P.types) rfl
    let hooks := (sites.combine terms rfl).hooks
    (linkFilesWith _ P.types hooks fs).map fun b =>
      let ns := publicNames b.exports
      ["defaultCompare", "defaultLess", "defaultLessEq", "defaultGreater", "defaultGreaterEq"].all fun x =>
        let k := ["Basic_classes", x]
        let p : Surface.Path := ⟨⟨default, "Basic_classes"⟩, [⟨default, x⟩]⟩
        (ns.unavailableAt k).isSome && b.world.vacant k && (b.world.inlineAt k).isNone &&
          locked t ns p k && !marked t ns p k

private def decl := "type ordering = LT | EQ | GT "
private def sites := "declare hol target_rep type ordering = `ordering`
declare hol target_rep function LT = `LESS`
declare hol target_rep function EQ = `EQUAL`
declare hol target_rep function GT = `GREATER`
let f (x : bool) = if x then LT else GT"

#guard (run (decl ++ sites)).toOption == some [true, true, true]
#guard (run (decl ++ sites) "basic_classes.lem" .isabelle).toOption == some [false, false, false]
#guard !(run (decl ++ sites) "other.lem").isOk
#guard !(run ("type ordering = LT | GT | EQ " ++ sites)).isOk
#guard !(run ("type ordering = LT | EQ | GT | Other " ++ sites)).isOk
#guard !(run ("type ordering = LT of bool | EQ | GT " ++ sites)).isOk
#guard !(run (decl ++ "declare hol target_rep type bool = `ordering`")).isOk
#guard !(run (decl ++ "declare hol target_rep function LT = `GREATER`")).isOk
#guard !(run (decl ++ "let other = EQ declare hol target_rep function other = `EQUAL`")).isOk
#guard !(run (decl ++ "module M = struct type other = LT | X
    declare hol target_rep function LT = `LESS` end")).isOk
#guard !(run (decl ++ sites ++ " declare hol target_rep function GT = `GREATER`")).isOk

end Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Tests
