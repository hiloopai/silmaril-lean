module

import Silmaril.Logic.Lem.Pattern.Character.Tests
import Silmaril.Logic.Lem.Pattern.Examples
import Silmaril.Logic.Lem.Pattern.Expression.Tests
import Silmaril.Logic.Lem.Pattern.Linker.Tests
import Silmaril.Logic.Lem.Pattern.NominalNat.Tests
meta import Silmaril.Logic.Lem.Pattern.Examples
import Silmaril.Logic.Lem.Pattern.Optional.Examples
meta import Silmaril.Logic.Lem.Pattern.Optional.Examples

/-! # Parsed matches evaluated as Core terms -/

namespace Silmaril.Logic.Lem.Pattern.Tests

open Core Pattern.Examples
attribute [local instance] types

private def allRow : Clause model outer pkt .nat := ⟨.wild, by decide, .var (1 : Fin 2)⟩

example : (compileTotal? data (.var 0) [tagRow, allRow]).isSome = true := rfl
example : compileTotal? data (.var 0) [tagRow] = none := rfl
example : compileTotal? data (.var 0) ([] : List (Clause model outer pkt .nat)) = none := rfl

private def rejects (out : Result (Option Nat)) (reason : String) : Bool :=
  match out with
  | .error e => e.message == reason && e.span.start.line == 1
  | .ok _ => false

private def packetRows :=
  "Demo.Tag (n + 2) true -> n | Tag input _ -> input | Empty -> 8"

private def onPacket (rows : String) (p : Option (Nat × Bool)) :=
  run pkt rows p

#guard (onPacket packetRows (some (5, true))).toOption == some (some 3)
#guard (onPacket packetRows (some (2, true))).toOption == some (some 0)
#guard (onPacket packetRows (some (1, true))).toOption == some (some 1)
#guard (onPacket packetRows (some (5, false))).toOption == some (some 5)
#guard (onPacket packetRows none).toOption == some (some 8)
#guard (onPacket "_ -> 9 | Empty -> 8" none).toOption == some (some 9)
#guard (onPacket "Tag x _ -> x" none).toOption == some none
#guard (onPacket "Tag x _ -> x" (some (0, false))).toOption == some (some 0)

#guard rejects (onPacket "Tag x -> 1" none) "constructor arity mismatch"
#guard rejects (onPacket "Demo.Missing -> 1" none) "expected a constructor"
#guard rejects (onPacket "Tag x x -> x" none) "duplicate pattern binding"
#guard rejects (onPacket "Tag x _ -> x | Empty -> x" none) "out of scope"
#guard rejects (onPacket "Tag _ b -> b" none) "expected nat"
#guard rejects (run .bool "Empty -> 1" true) "constructor type mismatch"
#guard rejects (run .bool "n + 1 -> 2" false) "unresolved numeric offset"
-- Bare, unsaturated or lexically shadowed names may bind. Qualification never binds.
#guard (run .nat "Tag -> Tag" (4 : Nat)).toOption == some (some 4)
#guard (run .nat "Empty -> Empty" (7 : Nat) "Empty").toOption == some (some 7)
#guard rejects (run .nat "Demo.Empty -> 0" (7 : Nat) "Empty") "constructor type mismatch"

#guard (run text "\"a\\n\" -> 1 | _ -> 0" "a\n").toOption == some (some 1)
#guard (run text "\"abc\" -> 1" "Abc").toOption == some none
#guard rejects (onPacket "\"abc\" -> 1" none) "unresolved pattern literal"

private def listRows := "[(x : nat); 0x2] -> x | h :: _ -> 6 | [] -> 9"

private def onList (xs : List Nat) := (run (.list .nat) listRows xs).toOption

#guard onList [4, 2] == some (some 4)
#guard onList [4, 2, 0] == some (some 6)
#guard onList [4] == some (some 6)
#guard onList [] == some (some 9)
#guard rejects (run .nat "(x : bool) -> x" (1 : Nat)) "pattern annotation mismatch"
#guard rejects (run .nat "(x as x) -> x" (1 : Nat)) "duplicate pattern binding"
#guard (run .nat "((x + 3) as whole) -> whole" (4 : Nat)).toOption == some (some 4)
#guard (run (.prod .bool payload) "(true, n, false) -> n"
  (true, (5 : Nat), false)).toOption == some (some 5)

private def onRecord (rows : String) := run payload rows ((8 : Nat), true)

#guard (onRecord "<| flag = false |> -> 0 | <| count = n |> -> n").toOption == some (some 8)
#guard rejects (onRecord "<| count = x; Demo.count = y |> -> x") "duplicate record field"
#guard rejects (onRecord "<| missing = _ |> -> 0") "unknown field for this type"

private def onVector (rows : String) := run (vector .nat 3) rows (fun i => i.val + 1)

#guard (onVector "[|1; x; 3|] -> x").toOption == some (some 2)
#guard (onVector "[|3; x; 1|] -> x").toOption == some none
#guard (onVector "[| [|x|] [|2; y|] |] -> y").toOption == some (some 3)
#guard (onVector "[| prefix [|x|] |] -> x").toOption == some (some 3)
#guard rejects (onVector "[|x; y|] -> x") "vector length mismatch"
#guard rejects (onVector "[| x y |] -> 0") "ambiguous vector segment widths"
#guard rejects (onVector "[| [|x|] [|y|] |] -> 0") "vector segments do not fill the input"
#guard rejects (onVector "[| [|x; y|] [|a; b|] |] -> 0") "vector segment outside the input"

private def certifies (t : Ty 0) (rows : String) : Option Bool := do
  let f ← (Surface.parseFile s!"let f = function {rows} end").toOption
  let [⟨_, .value (.plain _ b)⟩] := f.decls | none
  let .cases none arms := b.body.val | none
  let cs ← (resolver.arms [] t .nat natBody arms).toOption
  return covered cs

private def diagonal := "(true, true) -> 1 | (false, false) -> 0"
private def bools : Ty 0 := .prod .bool .bool

#guard certifies bools diagonal == some false
#guard certifies bools (diagonal ++ " | (_, true) -> 2") == some false
#guard certifies bools (diagonal ++ " | (_, true) -> 2 | (true, _) -> 3") == some true
#guard certifies (.list .bool) "[] -> 0 | [true] -> 1 | [false] -> 2 | _ :: _ :: _ -> 3" == some true
#guard certifies (.list .bool) "[] -> 0 | [true] -> 1 | _ :: _ :: _ -> 2" == some false
#guard certifies .nat "0 -> 0 | 1 -> 2 | n + 2 -> n" == some true
#guard certifies .nat "0 -> 0 | n + 2 -> n" == some false
#guard certifies .nat "n + 1000000 -> n | 0 -> 0 | n + 1 -> n" == some true
#guard certifies payload "<| flag = false |> -> 0 | <| flag = true |> -> 1" == some true
-- Even a complete table of names carries no proof of coverage.
#guard certifies pkt packetRows == some false

private def optionalRows := "Absent -> false | Present false -> true | Present true -> false"

#guard (Optional.Examples.run optionalRows none).toOption == some false
#guard (Optional.Examples.run optionalRows (some false)).toOption == some true
#guard (Optional.Examples.run optionalRows (some true)).toOption == some false
#guard (Optional.Examples.run "Present x -> x | Absent -> false" (some true)).toOption == some true
#guard (Optional.Examples.run "Absent -> false | Present true -> false" none).toOption.isNone

#guard (Optional.Examples.eval "let ok = match Demo.Present [true] with
  Absent -> false | Present [] -> false | Present (x :: _) -> x end").toOption == some true
#guard (Optional.Examples.eval "let ok = match Present (Present false) with
  Absent -> false | Present Absent -> false
  | Present (Present x) -> match x with false -> true | true -> false end end").toOption == some true
#guard (Optional.Examples.eval "let ok = match Present true with
  Present x -> x end").toOption.isNone

-- An unparenthesized constructor in a local let is a pattern, even though
-- the parser classifies its head as a function.
#guard match Optional.Examples.eval "let ok = let Present x = Present true in x" with
  | .error e => e.message == "pattern coverage unproved"
  | .ok _ => false
#guard (Optional.Examples.eval "let Absent = false").toOption.isNone

end Silmaril.Logic.Lem.Pattern.Tests
