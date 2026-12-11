module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

/-! # Opt-in source readback with the original Function import closure -/

open Silmaril.Logic.Lem Elaboration Reconstruction.Expression.Read.Combined

private def client : String := "import Function
  val pairPick : forall 'a. ('a * 'a) -> 'a
  let pairPick (x,y) = [|x;y|].[1]
  val clientPick : bool -> bool
  let clientPick b = match b with
  | true -> Function.comb (fun c -> c) (fun d -> pairPick (false,d)) ([|false;b|].[1])
  | _ -> false
  end
  val secondPick : bool -> bool
  let secondPick b = pairPick (false,b)
  val trial : bool -> bool
  let trial b = Function.comb (fun c -> c) (fun d -> pairPick (false,d)) ([|false;b|].[1])
  val viaPair : bool -> bool
  let viaPair b = [| (match b with true -> pairPick (false,b) | _ -> false end); true |].[0]
  val viaId : bool -> bool
  let viaId b = [| (match b with true -> Function.id b | _ -> false end); true |].[0]
  val viaCurry : bool -> bool
  let viaCurry b = match b with true -> Function.curry pairPick false ([|false;b|].[1]) | _ -> false end
  val viaComb : bool -> bool
  let viaComb b = match b with true -> Function.comb secondPick secondPick ([|false;b|].[1]) | _ -> false end"

private def replay (target : Surface.Target) (ss : Sources) : IO Unit := do
  match Standard.linkSources target ss (some Tests.Numbers.predicates) with
  | .error err => throw <| IO.userError (reprStr err)
  | .ok d =>
    let mut found : List Key := []
    for job in d.development.files.jobs do
      if let .definition key _ (some sig) _ := job then
        let some u := public? d key sig | throw <| IO.userError s!"declined {repr key}"
        unless u.value.key == key do throw <| IO.userError s!"unexpected alias at {repr key}"
        found := key :: found
    let expected := if target == .hol then 21 else 19
    unless found.length == expected && found.eraseDups.length == expected do
      throw <| IO.userError s!"unexpected definition inventory for {repr target}"
    for k in [["Basic_classes", "unsafe_structural_inequality"], ["Function", "comb"], ["Mixed", "clientPick"]] do
      unless found.contains k do throw <| IO.userError s!"missing {repr k}"
    IO.println s!"{repr target} {ss.length} sources, {expected} explicitly typed ordinary jobs read"
    IO.println (String.intercalate " " (found.reverse.map (String.intercalate ".")))

public def main (args : List String) : IO Unit := do
  let some root := args.head? | throw <| IO.userError "expected Lem library path"
  let mut ss : Sources := [("mixed.lem", client)]
  for stem in ["function", "basic_classes", "bool"] do
    let name := stem ++ ".lem"
    ss := ss ++ [(name, ← IO.FS.readFile (System.FilePath.mk root / name))]
  replay .hol ss
  replay .isabelle ss
