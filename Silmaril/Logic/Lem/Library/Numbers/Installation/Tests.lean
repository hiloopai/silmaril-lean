module

import all Silmaril.Logic.Lem.Library.Numbers.Installation.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Library.Numbers.Installation.Thms

/-! # Monomorphic inputs with identical schemes and different operations -/

namespace Silmaril.Logic.Lem.Library.Numbers.Installation.Tests
open Core Elaboration CrossTarget.Scheduled
open scoped Shallow
attribute [local instance] TypeModel.unit

private abbrev divOp : Op .unit := ⟨"Num", "natDiv", binary .nat, Nat.div⟩
private abbrev modOp : Op .unit := ⟨"Num", "natMod", binary .nat, Nat.mod⟩
private abbrev small : Catalogue .unit := ⟨.hol, [], [divOp, modOp]⟩
private abbrev w := World.start small.rules .unit
private def inc := includeThrough (w.includes (r := small.rules) rfl rfl) (Basis.onSelf small.model)
private def divBody := (divOp.body (C := small) (by simp)).map inc.hom
private def modBody := (modOp.body (C := small) (by simp)).map inc.hom
private def added (b : Body w.frag divOp.scheme) := Extension.add w divOp.key divOp.scheme b rfl

example : (defines? divOp.key divBody (added divBody)).isSome := by decide +kernel
example : (defines? divOp.key divBody (added modBody)).isNone := by decide +kernel
example : (defines? divOp.key divBody ((added divBody).comp (.id _))).isNone := by decide +kernel

private abbrev fake : Op .unit := ⟨"Num", "natDiv", binary .nat, Nat.mod⟩
private abbrev clash : Catalogue .unit := ⟨.hol, [], [divOp, fake]⟩

example : (clash.symbolEq _ (.op divOp (by simp)) (.op fake (by simp))).isNone := by
  decide +kernel

private def files := lem_files% ["num.lem" => "val natDiv : nat -> nat -> nat",
  "use.lem" => "open import Num let quotient x y = natDiv x y"]

-- The input covers the requested declaration, but not the entire catalogue.
private def probe (t : Surface.Target) : Bool :=
  match Standard.linkFiles t files.val with
  | .error _ => false
  | .ok ⟨p,b⟩ =>
    let i := Component.refl p.rules (D := p.types)
    let hits := (sites b.files).filterMap fun z => (atSite? p i b z).map (·.op.key)
    hits == [divOp.key] && (complete? p i b).isNone

set_option maxRecDepth 60000 in
example : probe .hol && probe .isabelle := by lem_rfl

open Reconstruction Reconstruction.Whole
set_option maxRecDepth 60000

private def project (isa : Bool) :=
  files.standard (if isa then .isabelle else .hol) (by cases isa <;> decide +kernel)

-- Both the original val and the client's operand must match in this batch.
example (isa : Bool) :
    let d := project isa
    let A := Alignment.ordinary.union (law (table d.prepared))
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development), x.Matches A :=
  let p := (project isa).prepared
  let R := (Reader.ordinary (some p.rules)).atTypes p.types
  (R.union (reader p (Component.refl p.rules))).covers _ rfl rfl (by cases isa <;> lem_rfl)

end Silmaril.Logic.Lem.Library.Numbers.Installation.Tests
