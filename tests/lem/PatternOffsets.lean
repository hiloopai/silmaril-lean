module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! The six pinned Num assertions that exercise numeral and offset patterns. See patterns.sh. -/

open Silmaril.Logic.Lem

private def slice (text : String) (ranges : List (Nat × Nat)) :=
  let lines := text.splitOn "\n"
  String.intercalate "\n" (ranges.flatMap fun (first, last) =>
    (lines.drop (first - 1)).take (last - first + 1))

-- Compare naturals by both inequalities and strings byte for byte.
-- These executable instances belong to the Lean replay client.
private def comparisons := "open import Bool Basic_classes Num String String_extra
val sameNat : nat -> nat -> bool
let sameNat x y = natLessEqual x y && natLessEqual y x
instance (Eq nat)
  let (=) = sameNat
  let (<>) x y = not (sameNat x y)
end
instance (Eq natural)
  let (=) x y = naturalLessEqual x y && naturalLessEqual y x
  let (<>) x y = not (naturalLessEqual x y && naturalLessEqual y x)
end
val sameBytes : list char -> list char -> bool
let rec sameBytes l r = match l with
  | [] -> (match r with [] -> true | _ -> false end)
  | x::xs -> (match r with [] -> false | y::ys -> sameNat (ord x) (ord y) && sameBytes xs ys end)
end
instance (Eq string)
  let (=) x y = sameBytes (toCharList x) (toCharList y)
  let (<>) x y = not (sameBytes (toCharList x) (toCharList y))
end
"

public def main (args : List String) : IO Unit := do
  let dir ← match args with
    | [dir] | ["--client", dir] => pure dir
    | _ => throw (IO.userError "expected the pinned Lem library directory")
  let read := fun file => IO.FS.readFile (System.FilePath.mk dir / file)
  let num ← read "num.lem"
  let claims := slice num [(1779, 1801), (1832, 1854)]
  if args.head? == some "--client" then
    -- OCaml uses the complete original libraries and their own instances.
    return ← IO.println ("open import Bool Basic_classes Num\n" ++ claims)
  let sources := [
    ("bool.lem", ← read "bool.lem"),
    ("basic_classes.lem", slice (← read "basic_classes.lem") [(5, 7), (22, 25)]),
    ("num.lem", slice num [(12, 12), (33, 35), (123, 125), (233, 241), (252, 252), (418, 426), (438, 438)]),
    ("string.lem", slice (← read "string.lem") [(50, 50)]),
    ("string_extra.lem", slice (← read "string_extra.lem") [(20, 20)])]
  for target in [Surface.Target.hol, .isabelle] do
    let check := (Standard.linkSources target sources).bind fun lib =>
      Standard.linkAfter lib [("use.lem", comparisons ++ claims)]
    match check with
    | .error e => throw (IO.userError (toString e))
    | .ok d =>
      let cs := d.development.claims
      unless cs.length == 22 + 6 && cs.all Elaboration.Claim.run do
        throw (IO.userError "missing or false assertion")
  IO.println "Both targets checked the six original nat and natural offset assertions."
