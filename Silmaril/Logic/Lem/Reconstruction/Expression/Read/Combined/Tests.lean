module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Reading an erased argument and a nested use of four installed profiles -/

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
