module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.ToIsabelle.Tuple.Example
meta import Silmaril.Logic.Lem.ToIsabelle.Tuple.Example

/-! # Check the original three files, then export the fixed native matrices -/

open Silmaril.Logic.Lem Core Elaboration Standard.VerifiedTargets ToIsabelle.Tuple

private def laws := [Law.fst_snd, .curry_uncurry, .uncurry_curry]

private def link (ss : Sources) := Standard.linkSources .isabelle ss (some Tests.Numbers.predicates)

private def checkLaws (ss : Sources) (rejected : List Law) : IO Unit := do
  let .ok p := link ss | throw (IO.userError "source link failed")
  let some i := imports? p | throw (IO.userError "Missing import contract")
  for x in laws do
    let r := (compareLaw? p i x).map fun m => (⟨m.val, m.proved⟩ :
      {g : Shallow.NamedObligation p.development ["Tuple", x.name] // g.Holds})
    unless r.isNone == rejected.contains x do throw (IO.userError x.name)
    IO.println s!"{x.name} accepted={r.isSome}"

private def mutate (ss : Sources) (original replacement : String) : IO Sources := do
  let out := ss.map fun (file, text) => (file, text.replace original replacement)
  if out == ss then throw (IO.userError "mutation missed")
  return out

-- Emit ML term constructors only from the fixed, typed Lean templates.
-- No text from a Lem source file is used to generate ML.
private def mlType {n} : Ty n → String
  | .param i => "(param " ++ toString i.val ++ ")"
  | .arr a b => "(" ++ mlType a ++ " --> " ++ mlType b ++ ")"
  | .prod a b => "(HOLogic.mk_prodT (" ++ mlType a ++ ", " ++ mlType b ++ "))"
  | .bool => "HOLogic.boolT"
  | _ => "unsupported_type"

private def mlBody {n d} : Core.Linked fragment n d → String
  | .var i => "(Bound " ++ toString (d - 1 - i.val) ++ ")"
  | .app f x => "(" ++ mlBody f ++ " $ " ++ mlBody x ++ ")"
  | .global r =>
    "(Const (\\<^verbatim>\\<open>" ++ String.intercalate "." (Op.name r.sym) ++ "\\<close>, " ++ mlType r.type ++ "))"
  | .bool b => if b then "@{term True}" else "@{term False}"
  | .lam .. => "unsupported_abstraction"

private def mlProp (s : Sentence fragment) : String :=
  let body := (List.ofFn s.ctx).foldr (fun a t =>
    "(all " ++ mlType a ++ " " ++ t ++ ")") (mlBody s.body.erase)
  "HOLogic.mk_Trueprop " ++ body

private def checkClient (ss : Sources) (ok : Bool) : IO Unit := do
  let .ok p := link ss | throw (IO.userError "client link failed")
  let some i := imports? p | throw (IO.userError "missing client imports")
  if h : (p.development.claim? ["Client", "yes"]).isSome then
    let q := Shallow.namedClaim p.development _ h
    let cert := (Example.client? i q).map fun c => PLift.up (Example.transferred i q c)
    unless cert.isSome == ok do throw (IO.userError "unexpected result for client")
    IO.println s!"Client.yes accepted={cert.isSome}"
  else throw (IO.userError "missing assertion")

private def sources {ss} (_ : Shallow.Parsed ss) := ss

public def main (args : List String) : IO Unit := do
  let [dir, out] := args | throw (IO.userError "expected library and output directories")
  let ss : Sources ← ["bool.lem", "basic_classes.lem", "tuple.lem"].mapM fun (k : String) => do
    return (k, ← IO.FS.readFile (System.FilePath.mk dir / k))
  checkLaws ss []
  checkLaws (← mutate ss "pairEqual = unsafe_structural_equality"
    "pairEqual = unsafe_structural_inequality") [.fst_snd]
  checkLaws (← mutate ss "uncurry (curry f) xy = f xy"
    "uncurry (curry f) xy <> f xy") [.curry_uncurry]
  let altered ← mutate ss "fst (v1, v2) = v1" "fst (v1, v2) = if true then v1 else v1"
  let .ok p := link altered | throw (IO.userError "altered projection failed to link")
  unless (check? p .fst).isNone && (check? p .snd).isSome do
    throw (IO.userError "an altered projection must fail independently")
  let props := laws.map (fun x => mlProp x.native) ++ [mlProp (Example.ground true).close]
  IO.FS.writeFile (System.FilePath.mk out / "matrices.ML")
    ("val expected = [" ++ String.intercalate ",\n" props ++ "]\n")
  let [_, (_, client)] := sources Example.files | throw (IO.userError "missing client")
  let positive := client.replace "assert no : keep false" ""
  let full := ss ++ [("client.lem", positive)]
  checkClient full true
  checkClient (← mutate full "fst (b, false)" "snd (b, false)") false
  IO.FS.writeFile (System.FilePath.mk out / "client.lem") positive
