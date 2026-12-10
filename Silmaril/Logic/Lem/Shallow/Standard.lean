module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Shallow.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
import all Silmaril.Logic.Lem.Datatype.Thms
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Datatype.Adapter.Setup.Compare
import all Silmaril.Logic.Lem.Datatype.Adapter.Defs
import all Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Resolver
import all Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Thms
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Constructor
import all Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Prepare
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Sugar.Adapter.Check
import all Silmaril.Logic.Lem.Sugar.Adapter.Hints
import all Silmaril.Logic.Lem.Sugar.Source.Check

/-! # Literal Lem developments under the standard combined policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration

variable {t : Surface.Target} {ss prev : Sources}

/-- Use the standard whole-file entry point on the certified parse,
optionally with a certified interpretation of full predicate quantification. -/
def Parsed.standardWith (p : Parsed ss) (t : Surface.Target)
    (full : Option ((D : Core.TypeModel) → Standard.Predicates D))
    (h : (Standard.linkFiles t p.val full).toOption.isSome) : Standard.Linked t ss :=
  let b := (success _ h).val
  ⟨b.1, p.val, p.property, b.2⟩

theorem Parsed.standardWith_ok (p : Parsed ss) {full} (h : (Standard.linkFiles t p.val full).toOption.isSome) :
    Standard.linkSources t ss full = .ok (p.standardWith t full h) := by
  unfold Standard.linkSources; split
  · rename_i e eq; cases eq.symm.trans p.property
  · rename_i fs eq; cases Except.ok.inj (eq.symm.trans p.property); rw [(success _ h).property]; rfl

def Parsed.standard (p : Parsed ss) (t : Surface.Target)
    (h : (Standard.linkFiles t p.val).toOption.isSome) : Standard.Linked t ss :=
  p.standardWith t none h

theorem Parsed.standard_ok (p : Parsed ss) (h : (Standard.linkFiles t p.val).toOption.isSome) :
    Standard.linkSources t ss = .ok (p.standard t h) :=
  p.standardWith_ok h

/-- Start a prefix using a table prepared for a larger batch. -/
def Parsed.start (p : Parsed ss) (plan : Standard.Prepared t)
    (h : (linkFilesWith plan.rules plan.types plan.hooks p.val).toOption.isSome) :
    Standard.Linked t ss :=
  ⟨plan, p.link plan.rules plan.types plan.hooks h⟩

/-- The prefix is linked under the supplied plan. Preparing the prefix
alone could select different carriers. -/
theorem Parsed.start_ok (p : Parsed ss) (plan : Standard.Prepared t)
    (h : (linkFilesWith plan.rules plan.types plan.hooks p.val).toOption.isSome) :
    plan.start ss = .ok (p.start plan h) := by
  unfold Standard.Prepared.start
  rw [p.link_ok h]; rfl

def Parsed.resume (p : Parsed ss) (imports : Standard.Linked t prev)
    (h : (linkAfter imports.prepared.hooks imports.development p.val).toOption.isSome) :
    Standard.Linked t (prev ++ ss) :=
  ⟨imports.prepared, p.after imports.source imports.prepared.hooks h⟩

theorem Parsed.resume_ok (p : Parsed ss) (imports : Standard.Linked t prev)
    (h : (linkAfter imports.prepared.hooks imports.development p.val).toOption.isSome) :
    Standard.linkAfter imports ss = .ok (p.resume imports h) := by
  unfold Standard.linkAfter; split
  · rename_i e eq; cases eq.symm.trans p.property
  · rename_i fs eq; cases Except.ok.inj (eq.symm.trans p.property); rw [(success _ h).property]; rfl

/-- Prepare and link one complete batch. -/
scoped macro "lem_standard% " files:term:max target:term:max : term =>
  `(Parsed.standard $files $target (by decide +kernel))

/-- Keep the result and proof of preparation on the complete input list. -/
scoped macro "lem_prepare% " target:term:max inputs:term:max : term =>
  `(success (Standard.prepare $target $inputs) (by decide +kernel))

/-- Explicitly enable the supplied full predicate model. -/
scoped macro "lem_standard% " files:term:max target:term:max " with " full:term:max : term =>
  `(Parsed.standardWith $files $target (some $full) (by decide +kernel))

/-- Use a previously prepared carrier table and policy. -/
scoped macro "lem_start% " files:term:max plan:term:max : term =>
  `(Parsed.start $files $plan (by decide +kernel))

/-- Extend standard imports on their original carriers. -/
scoped macro "lem_resume% " imports:term:max files:term:max : term =>
  `(Parsed.resume $files $imports (by decide +kernel))

end Silmaril.Logic.Lem.Shallow
