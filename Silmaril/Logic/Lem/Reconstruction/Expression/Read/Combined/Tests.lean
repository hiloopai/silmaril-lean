module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Reading an erased argument and nested uses of installed profiles -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Tests
open Elaboration Core
open scoped Shallow

private def batch : Sources :=
  [("use.lem", "open import Base
    val run : bool -> bool
    let run b = [| (match b with true -> keep (flipbit b) false | _ -> true end); b |].[0]"),
   ("base.lem", "class (Flip 'a) val flipbit : 'a -> bool end
    instance (Flip bool) let flipbit b = if b then false else true end
    val keep : forall 'a 'b. 'a -> 'b -> 'a
    let inline keep x y = x")]

private def inspect (target : Surface.Target) := (Standard.linkSources target batch).map fun d =>
  let sig : Elaboration.Signature := ⟨[], .arr .bool .bool⟩
  let key := ["Use", "run"]
  ((public? d key sig).isSome, (Mixed.public? (Mixed.standard d) key sig).isSome)

#guard (inspect .hol).toOption == some (true, false)
#guard (inspect .isabelle).toOption == some (true, false)

private def base := "type row = <| value : bool; flag : bool |>
  class (Tag 'a) val tag : 'a -> bool end
  instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
  instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
  val keep : forall 'a 'b. 'a -> 'b -> 'a
  let inline keep x y = x"

private def run (name bits : String) :=
  "val " ++ name ++ " : list bool
  let " ++ name ++ " = [(<| old with flag = false; value =
       match old.flag with true -> [| keep (tag " ++ bits ++ ") old.value; false |].[0] | _ -> false end
     |>).value | forall (old MEM [<| flag = true; value = false |>]) | true]\n"

private def profiles : Sources :=
  [("client.lem", "open import Base\n" ++ run "flat" "(true,false,true)" ++ run "nested" "(true,(false,true))"),
   ("base.lem", base)]

private def grouping (target : Surface.Target) : Option (List Bool × List Bool × Bool × Bool) := do
  let .ok d := Standard.linkSources target profiles | none
  let sig : Elaboration.Signature := ⟨[], .list .bool⟩
  let some f := public? d ["Client", "flat"] sig | none
  let some n := public? d ["Client", "nested"] sig | none
  let swapped := reader d [] f.ns 32 [] Fin.elim0 n.rhs.val (f.value.saved f.available)
  let foreign := reader d [] f.ns 32 [] Fin.elim0 (.backend "tag") (f.value.saved f.available)
  return (f.value.apply Fin.elim0, n.value.apply Fin.elim0, swapped.isSome, foreign.isSome)

-- The dictionary distinguishes two identically erased tuple operands
-- under a comprehension, full overwrite, pattern, vector and inline.
#guard grouping .hol == some ([true], [false], false, false)
#guard grouping .isabelle == some ([true], [false], false, false)

private def raw := lem_files% ["sample.lem" =>
  "val const : bool -> bool
   let inline const x = true
   val yes : bool
   let yes = const false"]

private def linked (isa : Bool) := raw.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private abbrev bit : Elaboration.Signature := ⟨[], .bool⟩
private def yes (isa : Bool) :=
  (public? (linked isa) ["Sample", "yes"] bit 10).get (by cases isa <;> lem_rfl)

example (isa : Bool) : denote (yes isa) Fin.elim0 = true := by
  rw [← denotes (yes isa)]
  cases isa <;> lem_rfl

-- The linked body is literally true. Neither an ordinary step nor
-- a single node of fuel can justify dropping the original argument.
example : (yes false).value.saved (yes false).available = .bool true := by lem_rfl
example : (ordinaryDefinition? (linked false).development ["Sample", "yes"] bit 10).isSome = false := by lem_rfl
example : (public? (linked false) ["Sample", "yes"] bit 1).isSome = false := by lem_rfl
example : (reader (linked false) [] (yes false).ns 10 [] Fin.elim0
    (yes false).rhs.val (.bool false)).isSome = false := by lem_rfl

run_cmd do
  for n in [``public?, ``reader, ``licensed, ``eval, ``denotes, ``hol4, ``isabelle, ``yes] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Tests
