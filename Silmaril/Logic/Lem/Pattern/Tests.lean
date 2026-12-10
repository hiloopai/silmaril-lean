module

import Silmaril.Logic.Lem.Pattern.Examples
meta import Silmaril.Logic.Lem.Pattern.Examples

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
#guard rejects (run .bool "n + 1 -> 2" false) "numeric offset requires nat"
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

end Silmaril.Logic.Lem.Pattern.Tests
