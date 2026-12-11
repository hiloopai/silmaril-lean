module

import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Install
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Examples
meta import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Install
meta import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

/-! # Combining readers for the same original Lem class declaration -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Tests
open scoped Shallow
open Classes.Reconstruction.Whole.Examples
open Lem.Reconstruction.Whole (InstallReaderAt)
set_option maxRecDepth 60000

private def both (isa : Bool) (a : CrossTarget.Scheduled.Site (link isa).world) :=
  let p := (project isa).prepared
  InstallReaderAt.union (install p.classes 32) (Lexical.install p 32) a.rules a.types a.install

example (isa : Bool) :
    let a := (paired isa).val
    (install (link isa).classes 32 a.rules a.types a.install).isNone := by
  cases isa <;> lem_rfl

example (isa : Bool) :
    let a := (paired isa).val
    (both isa a).isSome := by cases isa <;> lem_rfl

example (isa : Bool) :
    let a := (probe isa).val
    (both isa a).isSome := by cases isa <;> lem_rfl

-- Keep both rigid parameters of a structured formal and use the
-- shared literal rule in the body.
private def labels := lem_files% [
  "labels.lem" => "class (Tag 'a) val tag : 'a -> bool end
val label : forall 'a 'b. Tag 'a => ('a * 'b) -> string
let label (x,_) = if tag x then \"yes\" else \"no\""]

private def named (isa : Bool) := labels.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private def parameters? (isa : Bool) : Option (List String) :=
  let l := named isa
  let z := CrossTarget.Spine.standard l
  (CrossTarget.Scheduled.sites z.development.files).findSome? fun a =>
    (Lexical.read? l.prepared a.rules a.types a.install.extension a.scope a.decl a.pub 32).map fun b =>
      b.2.context.params

#guard parameters? false == some ["a","b"]
#guard parameters? true == some ["a","b"]

open Lem.Reconstruction (eraseBuild)
open Lem.Reconstruction.Expression.Read.Combined

-- Check a complete new file in the typed imports. The earlier class and
-- instance declarations are outside the batch being reconstructed.
private def client := lem_files% ["user.lem" => "open import Check
let useC x = tag x
assert yes : useC true"]

private def compileClient (isa : Bool) :=
  let d := project isa
  let p := d.prepared
  let b := d.development
  Elaboration.buildWith p.rules.target b.exports b.world
    (Elaboration.Hooks.forward (w := Elaboration.World.start p.rules p.types) p.hooks b.files.extension)
    client.val.length client.val

private def batch (isa : Bool) := (compileClient isa).toOption.get (by cases isa <;> lem_rfl)

example (isa : Bool) : (CrossTarget.Scheduled.sites (batch isa).files).length = 1 := by cases isa <;> lem_rfl

private theorem complete (isa : Bool) :
    let p := (project isa).prepared
    ∃ x : Lem.Reconstruction.Whole.BatchTree (Guarded.profile p (contractWith p.classes (Lexical.profile p)))
      p.rules.target client.val (eraseBuild (batch isa)),
      x.Matches (Guarded.alignment p (lawWith p.classes (Lexical.profile p))) :=
  (Guarded.reader _ (Lexical.install _ 32) 32).covers _ (project isa).development.files.extension.rules_eq
    (project isa).development.files.extension.types_eq (by cases isa <;> lem_rfl)

example (isa : Bool) : (batch isa).files.claims.map Elaboration.Claim.run = [true] := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Tests
