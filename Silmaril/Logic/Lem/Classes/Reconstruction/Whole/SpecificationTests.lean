module

import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Specification
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Install
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Examples
import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

/-! # A complete original file with signed dictionary definitions -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.SpecificationTests
open scoped Shallow
open Classes.Reconstruction.Whole.Examples
open Lem.Reconstruction.Whole (Contract InstallReaderAt)
open Lem.Reconstruction.Expression.Read.Combined
set_option maxRecDepth 60000

private def header? (isa : Bool) (a : CrossTarget.Scheduled.Site (link isa).world) :=
  Specification.read? (link isa).classes a.rules a.install.extension a.scope a.decl a.pub 32

private def spec (isa : Bool) :=
  ((jobs isa).attach.find? fun a => (a.val.pub.pending.map Prod.fst) == some "probe").get
    (by cases isa <;> lem_rfl)

private def signed (isa : Bool) := (header? isa (spec isa).val).get (by cases isa <;> lem_rfl)

example (isa : Bool) :
    let b := signed isa
    b.ascii = some "ask" ∧ b.sig.qualified = (checked isa).1.q := by cases isa <;> constructor <;> lem_rfl

example (isa : Bool) :
    let a := (spec isa).val
    let b := signed isa
    a.install.world.lookup (a.scope.key b.name.val) = none ∧
      ∃ c, (link isa).world.lookup (a.scope.key b.name.val) = some ⟨b.sig.qualified.lower, c⟩ :=
  ⟨((signed isa).posted.absent (signed isa).fresh).1,
    (signed isa).discharged (link isa).development (CrossTarget.Scheduled.Site.job_mem (spec isa).property)⟩

-- Permuting the predicates here preserves the published lowered
-- type. The posted note still has to match their original order.
private def swapped (isa : Bool) : Option (Bool × Bool) := do
  let a := (spec isa).val
  let b := signed isa
  let ty := { b.ty with quant := b.ty.quant.map fun q => { q with classes := q.classes.reverse } }
  let d := { a.decl with val := .spec b.name b.ascii ty }
  let sig ← (Source.signatureIn a.scope.visible
    ((Declarations.prior (link isa).classes a.rules a.scope).constraints a.scope.visible) 32 ty).toOption
  let pub := Adapter.signatureNames b.name.val b.ascii sig
  letI := Specification.samePublication a.pub pub
  some (decide (a.pub = pub),
    (Specification.read? (link isa).classes a.rules a.install.extension a.scope d a.pub 32).isSome)

example (isa : Bool) : swapped isa = some (true, false) := by cases isa <;> lem_rfl

example (isa : Bool) : (jobs isa).length = 9 := by cases isa <;> lem_rfl

private def allJobs (isa : Bool) :=
  let p := (project isa).prepared
  Guarded.reader p (InstallReaderAt.union (Declarations.installReader p 512)
    (InstallReaderAt.union (Specification.install p.classes 32) (Lexical.install p 32))) 32

example (isa : Bool) :
    let p := (project isa).prepared
    let C : Contract := Contract.union (Declarations.contract p.classes)
      (Contract.union (Specification.contract p.classes) (contractWith p.classes (Lexical.profile p)))
    let L : Contract.Law C := Contract.Law.union (Declarations.law p.classes)
      (Contract.Law.union (Specification.law p.classes) (lawWith p.classes (Lexical.profile p)))
    ∃ x : Lem.Reconstruction.Whole.BatchTree (Guarded.profile p C) p.rules.target files.val
      (Lem.Reconstruction.eraseBuild (project isa).development), x.Matches (Guarded.alignment p L) :=
  (allJobs isa).covers (project isa).development rfl rfl (by cases isa <;> lem_rfl)

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.SpecificationTests
