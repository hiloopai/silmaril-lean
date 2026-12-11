module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Inputs.Examples
import all Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
meta import Lean.Util.CollectAxioms

/-! # One target interpretation for a fold, a primitive group and their claims -/

namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
open Development Development.Target
open scoped Shallow
set_option maxRecDepth 30000

public theorem hol4_mixed (V : HOL4.FromLem.Family.Supply) :
    Joint (hol4 V) (project false) (fixed (start (project false))) (runtime (start (project false))) :=
  Proofs.mixed _ (HOL4.FromLem.Family.lower_modelExpansive V) false

public theorem isabelle_mixed :
    Joint isabelle (project true) (fixed (start (project true))) (runtime (start (project true))) :=
  Proofs.mixed _ ToIsabelle.modelExpansive true

public theorem hol4_fold (V : HOL4.FromLem.Family.Supply)
    (C : Development.Contract (start (Curried.Examples.linked false)).frag)
    (M : (Development.Signature.mk (start (Curried.Examples.linked false)) C).Model) :
    Joint (hol4 V) (Curried.Examples.linked false) C M.val :=
  Proofs.fold _ (HOL4.FromLem.Family.lower_modelExpansive V) false C M

public theorem isabelle_fold (C : Development.Contract (start (Curried.Examples.linked true)).frag)
    (M : (Development.Signature.mk (start (Curried.Examples.linked true)) C).Model) :
    Joint isabelle (Curried.Examples.linked true) C M.val :=
  Proofs.fold _ ToIsabelle.modelExpansive true C M

-- Check that both kinds of installation are present and that the
-- later assertions actually hold at the designated runtime.
public theorem observations (isa : Bool) :
    (CrossTarget.Scheduled.sites (project isa).development.files).map
        (fun a => (a.pub.values, installs a.install.extension)) =
      [(["foldl"], false), (["even","odd"], true)] ∧
    (project isa).development.claims.map Elaboration.Claim.run = [true,true] := by
  cases isa <;> constructor <;> lem_rfl

universe u v

/-- All generated claims hold in the same target models as the jobs.
The two concrete observations exhaust the universal obligation list. -/
public theorem mixed_goals {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}
    {c : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler c) (isa : Bool)
    (X : B.Mod (c.sig (project isa).development.world.frag))
    (solved : E.Solves (project isa).development.files.extension X)
    (inputs : permitted pinned (project isa).development.files.extension (fixed (start (project isa)))
      ((c.mod _ X).reduct (Lem.Standard.VerifiedTargets.includeImports (project isa).development.files.extension))) :
    ∀ row ∈ Target.goals c (project isa).development, (B.I.obj (c.sig _)).Sat X row.2 :=
  Proofs.mixed_goals E isa X solved inputs

run_elab do
  for name in [``added_inputs, ``RealizedRows.witness, ``pinned_iff, ``group_iff, ``hol4_mixed, ``isabelle_mixed,
      ``hol4_fold, ``isabelle_fold, ``observations, ``mixed_goals] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
