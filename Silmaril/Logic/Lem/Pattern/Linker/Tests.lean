module

import Silmaril.Logic.Lem.Pattern.Linker.Examples.Thms
import Silmaril.Logic.Lem.Pattern.Linker.ImportTests
meta import Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs

/-! # Parsed patterns through standard, continued and combined linker hooks -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Tests

open Core Elaboration Examples

private def values (src : String) : Option (List Bool) :=
  (run [("test.lem", src)]).toOption.map fun xs => xs.map Prod.snd

private def fails (src reason : String) : Bool :=
  match run [("test.lem", src)] with
  | .error e => e.message.contains reason
  | .ok _ => false

private def continued : Option (List Bool) :=
  let hooks := (adapter .hol .unit).hooks
  match linkSourcesWith _ _ hooks [library], parseSources [client] with
  | .ok a, .ok bs => (linkAfter hooks a.development bs).toOption.map fun d => d.claims.map Claim.run
  | _, _ => none

#guard (run [client, library]).toOption == some
  [(["Use", "empty"], true), (["Use", "first"], true), (["Use", "last"], false)]
#guard continued == some [true, true, false]
#guard values "val f : bool -> (bool * bool) -> bool
  let f = fun x (a, b) -> let (x, y) = (x, a) in if x then y else b
  assert yes : f true (true,false) assert no : f false (true,false)" == some [true, false]
#guard values "val f : list bool -> bool
  let f = function [] -> true | [false] -> true | [true] -> false | h :: _ :: _ -> h end
  assert a : f [] assert b : f [true] assert c : f [true; false]" == some [true, false, true]
#guard values "let id x = x assert ok : id (match [true] with
  [] -> false | [b] -> id b | _ -> false end)" == some [true]
#guard values "assert a : match (true, false) with (true, x) -> x
  | (_, false) -> true | (false, true) -> true end" == some [false]
#guard values "val f : bool -> bool -> bool let f x =
  function false -> x | true -> false end assert a : f true false" == some [true]
#guard values "assert a : let ((x,y) as both) = (true,false) in
  match both with (b, _) -> if b then x else y end" == some [true]

#guard values "let f = function true -> false | false -> true end
  assert b : f false" == some [true]
#guard values "let f = function [] -> false | true :: _ -> true | false :: _ -> false end
  assert a : f [true] assert b : f []" == some [true, false]
#guard values "assert a : match [] with [false] -> false | _ -> true end" == some [true]
#guard fails "let f = function _ -> false | [true] -> true | true -> false end" "literal"

#guard fails "val f : bool -> bool let f = function true -> true end" "coverage unproved"
#guard fails "val f : list bool -> bool let f [b] = b" "coverage unproved"
#guard fails "assert a : let [x] = [true] in x" "coverage unproved"
#guard fails "assert a : match (true, false) with
  (true, true) -> true | (false, false) -> false end" "coverage unproved"
#guard fails "val f : bool -> (bool * bool) -> bool let f x (y,x) = y" "duplicate pattern"
#guard fails "assert a : match [true] with x :: _ -> x | [] -> x end" "unbound value"
#guard fails "assert a : match true with _ -> true | false -> missing end" "unbound value"
#guard fails "assert a : match true with _ -> [true] end" "type"
#guard fails "val f : list bool -> bool let f = function [] -> false | [x] -> x end" "coverage"

-- Another component fixes the numeral instance to naturals. Both the
-- scrutinee and an arm body must reach that hook through the common checker.
private def naturals : Rules where
  target := .hol
  expression f _ _ _ Γ e a t := ∃ rep n, e = .lit (.num rep n) ∧ a = .nat ∧
    HEq t ((Data.numeral (Γ := Γ) n).map f.data)

private def numbers : Adapter naturals .unit := fun _ i => {
  expression w hr _ ns ps _ ls Γ e _ :=
    match e with
    | ⟨_, .lit (.num raw k)⟩ =>
      let t := (Data.numeral (Γ := Γ) k).map w.data
      let h : naturals.expression w.frame ns ps ls Γ (.lit (.num raw k)) .nat t :=
        ⟨raw, k, rfl, rfl, HEq.rfl⟩
      some (.ok ⟨.nat, Checked.adapt t hr (i.rules.2.1 _ _ _ _ _ _ _ _ h)⟩)
    | _ => none }

private def numeric := "val f : nat -> nat
  let f = function 0 -> 9 | 1 -> 8 | n+2 -> n end
  assert ok : match f 2 with 0 -> true | _ -> false end
  assert ok2 : match f 0 with 9 -> true | _ -> false end"

private def combined {r} (h : Hooks (some r) .unit) (src : String) : Option (List Bool) :=
  (linkSourcesWith r .unit h [("test.lem", src)]).toOption.map fun d =>
    d.development.claims.map Claim.run

#guard combined ((adapter .hol .unit).combine numbers rfl).hooks numeric == some [true, true]
#guard combined (numbers.combine (adapter .hol .unit) rfl).hooks numeric == some [true, true]

end Silmaril.Logic.Lem.Pattern.Linker.Tests
