module

import Silmaril.Logic.Lem.Numeric.Source.Meaning.Standard
meta import Silmaril.Logic.Lem.Numeric.Source.Meaning.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A polymorphic family in a vector slice under a natural offset binder -/

namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests
open Reconstruction.Expression
open Elaboration (Component Rules DevelopmentWith)
open scoped Shallow

private def files := lem_files% ["sample.lem" => "
val choose : forall 'a ''w. ''w = 1 => 'a -> 'a -> 'a
let choose x y = [|x;y|].[''w]
val offset : nat -> nat
let offset i = match i with | n + 1 -> ([|i;choose i n|].[1 .. 2]).[0] | _ -> i end"]

private def sliced := lem_files% ["sample.lem" => "
val first : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a
let first v = v.[0]
val offset : nat -> nat
let offset i = match i with | n + 1 -> first ([|i;n|].[1 .. 2]) | _ -> i end"]

private abbrev sig : Elaboration.Signature := ⟨[], .arr .nat .nat⟩

section
variable {r : Rules} {D T : Core.TypeModel} {fs : List Surface.File} {b : DevelopmentWith r D fs}

private def read? (i : Read.Mixed.Inputs b T) :=
  Read.definition? b ["Sample","offset"] sig (code i []) (ready i []) (fun ns => (withFamilies i [] ns 16).step) 16

private def trial {ss} (_ : Shallow.Parsed ss) (t : Surface.Target) :=
  (Standard.linkSources t ss).toOption.map fun d =>
    let i := Read.Mixed.standard d
    ((read? i).isSome, (Read.Mixed.public? i ["Sample","offset"] sig 16).isSome)

#guard trial files .hol == some (true, false)
#guard trial files .isabelle == some (true, false)

#guard trial sliced .hol == some (true, false)
#guard trial sliced .isabelle == some (true, false)

end

-- Explicit carriers allow the kernel to reduce the whole first link.
private abbrev D := Numeric.Vector.types .unit
private abbrev target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private abbrev num (isa : Bool) := Numeric.Adapter.rules (target isa) .unit
private abbrev pat (isa : Bool) := Pattern.Linker.rules (target isa) D
private abbrev rules (isa : Bool) := (num isa).union (pat isa) rfl
private def hooks (isa : Bool) :=
  ((Numeric.Adapter.adapter (target isa) .unit).combine (Pattern.Linker.adapter (target isa) D) rfl).hooks

private def inputs {fs} (isa : Bool) (dev : DevelopmentWith (rules isa) D fs) : Read.Mixed.Inputs dev .unit :=
  let hr := dev.files.extension.rules_eq
  let hd := dev.files.extension.types_eq
  let vec := Numeric.Adapter.operations (Component.left (a := num isa) (b := pat isa) rfl) hr hd
  let part := Component.right (a := num isa) (b := pat isa) (D := D) rfl
  ⟨vec, .standard, Pattern.Linker.imports part hr hd, (), part.rules, hooks isa⟩

private def linked (isa : Bool) := files.link (rules isa) D (hooks isa) (by cases isa <;> lem_rfl)
private def reader (isa : Bool) := inputs isa (linked isa).development
private def cert (isa : Bool) := (read? (reader isa)).get (by cases isa <;> lem_rfl)

example (isa : Bool) :
    Elaboration.Lowers (linked isa).development.world (cert isa).ns [] [] Fin.elim0 (cert isa).rhs.val
      sig.result ((cert isa).value.saved (cert isa).available).erase :=
  (cert isa).result.lowers (licensed (reader isa) [] _
    (Adapter.calls (Component.left (a := num isa) (b := pat isa) (D := D) rfl).rules
      (linked isa).development.files.extension.rules_eq))

private theorem predecessor (isa : Bool) (n : Nat) :
    (cert isa).value.apply Fin.elim0 n = n - 1 := by cases isa <;> cases n <;> lem_rfl

private noncomputable def direct (isa : Bool) : Nat → Nat :=
  let b := (linked isa).development
  letI := D
  (cert isa).result.tree.denote (b.world.runtimeAt b.files.extension.types_eq)
    Fin.elim0 (meaning (reader isa) [] (cert isa).ns Fin.elim0) (fun j => j.elim0)

private theorem agrees (isa : Bool) : (cert isa).value.apply Fin.elim0 = direct isa := by
  apply (cert isa).denotes Fin.elim0 (meaning (reader isa) [] (cert isa).ns Fin.elim0)
  · cases isa <;> lem_rfl
  · cases isa <;> lem_rfl
  · exact realizes (reader isa) [] _ Fin.elim0

example (isa : Bool) (n : Nat) : direct isa n = n - 1 :=
  (congrFun (agrees isa).symm n).trans (predecessor isa n)

example (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) :
    (cert false).value.readHOL4 (cert false).available V stem Fin.elim0 = direct false :=
  ((cert false).value.readHOL4_eq ..).trans (agrees false)

example : (cert true).value.readIsabelle (cert true).available Fin.elim0 = direct true :=
  ((cert true).value.readIsabelle_eq ..).trans (agrees true)

run_cmd do
  for n in [``withFamilies, ``licensed, ``realizes, ``agrees, ``predecessor] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests
