module

import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Models
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Examples
import Silmaril.Logic.Lem.Pattern.Partial.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
meta import Lean.Util.CollectAxioms

/-! # The same class operands in every admitted interpretation -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.ModelTests
open Core Elaboration
open scoped Shallow
open Standard.Denotation.Whole (Meaning inputLaw qualifiedMeaningWith Justified)
open Lem.Reconstruction.Expression.Read.Combined.Guarded (readerWith alignment)
open Development.Target Standard.VerifiedTargets
set_option maxRecDepth 60000

-- The original probe survives a subsequent local inline alternative.
open Lem.Classes.Reconstruction.Whole.Examples in
example (isa : Bool) (I : Development.InstallPolicy)
    (C : Development.Contract (World.start (link isa).policy (link isa).types).frag)
    (N : (Development.linked (link isa).development I C).Model) :
    qualifiedMeaningWith _ _ (checked isa).2.installation (N.val.reduct (probe isa).val.suffix.hom) :=
  Body.agrees_at I C (probe isa).val (probe isa).property (checked isa).2 N

-- Unique primitive inputs for a ground definition and a replacement
-- carrying two identically typed dictionaries.
open Lem.Classes.Reconstruction.Whole.Examples in
example (isa alt : Bool) (I : Development.InstallPolicy) :
    let a := (site isa alt).val
    let e := a.install.extension
    ∃! J : Interpretation (Imports e), permitted I e (Development.fixed a.before) J ∧
      (restore e J).reduct e.hom = Development.runtime a.before :=
  runtime_assignment I (.inr (localBody isa alt).2.installation.authorized)

private def src := lem_files% ["base.lem" => "
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq bool) let (=) x y = if x then y else if y then false else true end
let (&&) x y = if x then y else false"]

-- reMs Lem 3802cb04, basic_classes.lem, lines 313–314 (NOTICES/Lem/LICENSE).
private def client := lem_files% ["client.lem" => "open import Base
val pairEqual : forall 'a 'b. Eq 'a, Eq 'b => ('a * 'b) -> ('a * 'b) -> bool
let pairEqual (a1, b1) (a2, b2) = (a1 = a2) && (b1 = b2)
assert yes : pairEqual (true,false) (true,false)
assert no : pairEqual (true,false) (true,true)"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def prep (isa : Bool) := (Shallow.success (Standard.prepare (target isa) src.val) (by cases isa <;> lem_rfl)).val
private def part (isa : Bool) := Pattern.Partial.Parameter.component (prep isa).patterns (prep isa).rules (prep isa).types
private def base (isa : Bool) := src.link _ _ (prep isa).parameterHooks (by cases isa <;> lem_rfl)

private def compile (isa : Bool) :=
  let p := prep isa
  let b := (base isa).development
  buildWith p.parameterRules.target b.exports b.world
    (Hooks.forward (w := World.start p.parameterRules p.types) p.parameterHooks b.files.extension)
    client.val.length client.val

private def batch (isa : Bool) := (compile isa).toOption.get (by cases isa <;> lem_rfl)

example (isa : Bool) : (batch isa).files.claims.map Claim.run = [true, false] := by cases isa <;> lem_rfl
example (isa : Bool) : (CrossTarget.Scheduled.sites (batch isa).files).length = 2 := by cases isa <;> lem_rfl

private def equality : Class :=
  ⟨["Base", "Eq"], [("=", .arr (.param 0) (.arr (.param 0) .bool))], false⟩

private def pairSig : Qualified :=
  let xy := Ty.prod (.param (0 : Fin 2)) (.param 1)
  ⟨⟨2, .arr xy (.arr xy .bool)⟩, [⟨equality, 0⟩, ⟨equality, 1⟩]⟩

private def exported (isa : Bool) :=
  (Shallow.value? (batch isa) ["Client", "pairEqual"] pairSig.lower).get (by cases isa <;> lem_rfl)

-- No law of either comparison is needed, even at coincident carriers.
private theorem pairEqual (isa : Bool) (δ : TyEnv 2) (x y : (δ 0).carrier × (δ 1).carrier)
    (f : (δ 0).carrier → (δ 0).carrier → Bool) (g : (δ 1).carrier → (δ 1).carrier → Bool)
    (a b : Bool) :
    (exported isa).apply δ (f, a) (g, b) x y = (if f x.1 y.1 then g x.2 y.2 else false) := by
  cases isa <;> lem_rfl

private def reader (isa : Bool) (I : Development.InstallPolicy) :=
  let p := prep isa
  readerWith p (part isa) (withSignatures I (Under.install p (part isa) 32 p.parameterHooks) 32) 32 p.parameterHooks

private theorem recovers (isa : Bool) (I : Development.InstallPolicy) :
    ((reader isa I).files? (batch isa).files (base isa).development.files.extension.rules_eq
      (base isa).development.files.extension.types_eq).isSome := by cases isa <;> lem_rfl

private theorem noBatch (isa : Bool) : Development.installs (batch isa).files.extension = false := by
  cases isa <;> lem_rfl

seal batch base

private def intended (isa : Bool) : Meaning
    (Lem.Reconstruction.Whole.Contract.union (Specification.contract ((prep isa).classes.trans (part isa)))
      (contractWith ((prep isa).classes.trans (part isa)) (Under.profile (prep isa) (part isa)))) :=
  let p := prep isa
  let inc := p.classes.trans (part isa)
  Meaning.union (Specification.meaning inc) (qualifiedMeaningWith inc (Under.profile p (part isa)))

private theorem justified (isa : Bool) (I : Development.InstallPolicy) :
    Justified (alignment (prep isa) (inputLaw I (intended isa))) (intended isa) (batch isa) I :=
  Standard.Denotation.Whole.aligned (P := I) (b := batch isa) (R := intended isa)
    (A := alignment (prep isa) (inputLaw I (intended isa)))
    (((reader isa I).files? (batch isa).files (base isa).development.files.extension.rules_eq
      (base isa).development.files.extension.types_eq).get (recovers isa I)).down (fun _ h => h)

-- The whole new batch can extend every permitted model of its typed imports.
example (isa : Bool) (I : Development.InstallPolicy)
    (C : Development.Contract (base isa).development.world.frag)
    (M : (Development.Signature.mk (base isa).development.world C).Model) :
    let e := (batch isa).files.extension
    ∃! J : Interpretation (Imports e), permitted I e C J ∧ (restore e J).reduct e.hom = M.val :=
  Standard.Denotation.Whole.assignment I (batch isa).files.extension C
    (Development.no_install_bijective I (batch isa).files.extension C (noBatch isa)) M

run_cmd do
  for n in [``Under.denotes, ``Adds.equation, ``Body.agrees_at, ``Specification.input_iff,
      ``runtime_assignment, ``pairEqual, ``recovers, ``justified, ``noBatch] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.ModelTests
