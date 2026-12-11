module

import Silmaril.Logic.Lem.Pattern.Linker.Examples.Thms
import Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree.Thms
import Silmaril.Logic.Lem.Pattern.Linker.ImportTests
import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
import Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests
import Silmaril.Logic.Lem.Pattern.Linker.TupleTests
import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Tests
import Silmaril.Logic.Lem.Pattern.Linker.Constraints.NestedTests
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

-- Destructuring uses only preceding definitions. An inner module may shadow
-- an import. The right-hand side still sees the previous binding.
#guard values "let (x,y) = (true,false)
  module N = struct let (x, y) = (y,x) end
  assert inner : N.x assert outer : x assert other : N.y" == some [false, true, true]
#guard values "let ((b, _) as both) = (false,true)
  assert a : b assert ok : match both with (_, y) -> y end" == some [false, true]
#guard values "val b [`ok`] : bool let (b, _) = (true, false) assert q : ok" == some [true]
#guard values "val xs : list bool val b : bool let (xs, b) = ([], true)
  assert a : match xs with [] -> b | _ :: _ -> false end" == some [true]
#guard values "let ((xs, b) : list bool * bool) = ([], true)
  assert a : match xs with [] -> b | _ :: _ -> false end" == some [true]
#guard values "let (x, y) = match true with true -> (true,false) | false -> (false,true) end
  assert a : x assert b : y" == some [true, false]
#guard values "let _ = false let (_, _) = (false,true) assert yes : true" == some [true]
#guard values "let [b] = [true] assert a : b" == some [true]
#guard fails "let [b] = [true;false] assert a : b" "coverage"
#guard fails "let [x] = [x]" "unbound"
#guard fails "let (true, b) = (true, true)" "coverage"
#guard fails "let (b, b) = (true, false)" "publication"
#guard fails "let ((x,y) as x) = (false,true)" "publication"
#guard fails "let x = true let (_,x) = (true,false)" "publication"
#guard fails "val x : bool let (x, y) = ([true], false)" "signature"
#guard fails "let (x, y) = (true, x)" "unbound value"
#guard fails "val x : bool let (x, y) = (true, x)" "preceding definition"
#guard fails "let _ = missing" "unbound value"
#guard fails "let (x, y) = (true, later) let later = false" "unbound value"
#guard fails "let rec f x = match x with true -> f false | false -> true end" "recursive"

-- Even if a companion planner advertises fewer names, the typed installer
-- must account for the complete source pattern.
private def shortened : Hooks (some (rules .hol .unit)) .unit :=
  {(adapter .hol .unit).hooks with plan := fun _ _ _ => some (.ok {values := ["b"]})}

#guard match linkSourcesWith _ _ shortened [("bad.lem", "let (a,b) = (true,false)")] with
  | .error e => e.message.contains "typed pattern binders"
  | .ok _ => false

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
  let (x,y) = (f 2, f 0)
  assert ok : match x with 0 -> true | _ -> false end
  assert ok2 : match y with 9 -> true | _ -> false end"

private def combined {r} (h : Hooks (some r) .unit) (src : String) : Option (List Bool) :=
  (linkSourcesWith r .unit h [("test.lem", src)]).toOption.map fun d =>
    d.development.claims.map Claim.run

#guard combined ((adapter .hol .unit).combine numbers rfl).hooks numeric == some [true, true]
#guard combined (numbers.combine (adapter .hol .unit) rfl).hooks numeric == some [true, true]

end Silmaril.Logic.Lem.Pattern.Linker.Tests
