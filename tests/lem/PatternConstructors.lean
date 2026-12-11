module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Replay constructor matches on the Lem backend examples and OCaml Light syntax -/

open Silmaril.Logic.Lem Elaboration

private def slice (text : String) (ranges : List (Nat × Nat)) :=
  let lines := text.splitOn "\n"
  String.intercalate "\n" (ranges.flatMap fun (lo, hi) =>
    (lines.drop (lo - 1)).take (hi - lo + 1))

-- A client of the original OCaml Light type. Overlap is deliberate.
private def inspect := "
let inspectType s =
  match s with
  | TE_var _ -> 0
  | TE_idxvar x _ -> x
  | TE_any -> 1
  | TE_arrow (TE_idxvar x _) t ->
      match t with TE_idxvar y _ -> x + y | _ -> x end
  | TE_arrow _ _ -> 2
  | TE_tuple [] -> 3
  | TE_tuple ((TE_idxvar _ (i + 1)) :: _) -> i
  | TE_tuple (_ :: _) -> 4
  | TE_constr _ _ -> 5
  end
"

private def probes := "
val nested : t (t nat) -> nat
let nested = test_const2
val syntaxTree : typexpr -> nat
let syntaxTree = inspectType
val sameNat : nat -> nat -> bool
let sameNat x y = if natLessEqual x y then natLessEqual y x else false
assert a : sameNat (test_const1 CC1) 1
assert b : sameNat (test_const1 (CC3 6)) 6
assert c : sameNat (test_const2 (CC3 CC1)) 1
assert d : sameNat (test_const2 (CC3 (CC2 7))) 7
assert e : sameNat (test_const2 (CC3 (CC3 8))) 16
assert f : sameNat (test_const2 (CC2 9)) 9
assert g : sameNat (test_const2 CC1) 1
assert h : sameNat (test22 (C3 2 5)) 7
assert i : sameNat (inspectType (TE_arrow (TE_idxvar 6 1) (TE_idxvar 7 1))) 13
assert j : sameNat (inspectType (TE_arrow (TE_idxvar 6 1) TE_any)) 6
assert k : sameNat (inspectType (TE_arrow (TE_tuple []) TE_any)) 2
assert m : sameNat (inspectType (TE_tuple [TE_idxvar 7 10; TE_any])) 9
assert n : sameNat (inspectType (TE_tuple [TE_idxvar 7 0])) 4
assert p : sameNat (inspectType (TE_tuple [])) 3
assert q : let g = function CC1 -> 1 | CC2 x -> x | CC3 y -> y + y end in sameNat (g (CC3 5)) 10
assert r : sameNat (match CC1 with CC1 -> 3 | CC2 x -> x | CC3 y -> y + y end) 3
"

public def main (args : List String) : IO Unit := do
  let dir ← match args with
    | [dir] | ["--client", dir] | ["--partial", dir] => pure dir
    | _ => throw (IO.userError "expected the pinned Lem library directory")
  let root := System.FilePath.mk dir / ".."
  let demo ← IO.FS.readFile (root / "tests/backends/pats-demo.lem")
  let header := "open import Num\n"
  let incomplete := header ++ slice demo [(3, 3), (57, 63)]
  if args.head? == some "--partial" then return ← IO.println incomplete
  let mono ← IO.FS.readFile (root / "tests/backends/pats3.lem")
  let caml ← IO.FS.readFile (root / "examples/ocaml_light/caml_typedef.lem")
  -- Append exactly the missing row to test_const2. test_const1 and
  -- test22 keep their original form, including the latter's annotation.
  let cases := header ++ String.intercalate "\n" [
    slice demo [(3, 3), (50, 62)], "    | CC3 CC1 -> 1", slice demo [(63, 63)],
    slice mono [(164, 171)], slice caml [(5, 5), (13, 13), (16, 39), (45, 51)], inspect]
  if args.head? == some "--client" then return ← IO.println (cases ++ probes)
  let num ← IO.FS.readFile (root / "library/num.lem")
  let lib := slice num [(33, 35), (52, 54), (233, 241), (252, 252), (261, 264), (292, 300)]
  for target in [Surface.Target.hol, .isabelle] do
    let link := fun src => Standard.linkSources target [("num.lem", lib), ("demo.lem", src)]
    match link incomplete with
    | .error err =>
      unless err.message == "pattern coverage unproved" do throw (IO.userError (toString err))
    | .ok _ => throw (IO.userError "accepted missing CC3 CC1")
    match (link cases).bind fun d =>
        Standard.linkAfter d [("use.lem", "open import Num Demo\n" ++ probes)] with
    | .error e => throw (IO.userError (toString e))
    | .ok d =>
      let w := d.development.world
      for (name, signed) in [("test_const2", "nested"), ("inspectType", "syntaxTree")] do
        let some f := w.lookup ["Demo", name] | throw (IO.userError s!"missing {name}")
        let some g := w.lookup ["Use", signed] | throw (IO.userError s!"missing {signed}")
        unless f.1 == g.1 do throw (IO.userError s!"unexpected inferred scheme for {name}")
      let cs := d.development.claims
      unless cs.length == 16 && cs.all Claim.run do throw (IO.userError "missing or false assertion")
  IO.println "Both targets checked 16 imported constructor probes and rejected the missing nested case."
