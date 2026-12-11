module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
import all Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples
import all Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples.Proofs
open Core Development Development.Target
open Lem.Standard.Denotation.Whole (Justified)
open scoped Shallow
set_option maxRecDepth 30000

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c) (cover : c.ModelExpansive) {t ss} (d : Lem.Standard.Linked t ss)

include cover in
private theorem joint (C : Development.Contract (start d).frag)
    (M : (Development.Signature.mk (start d) C).Model)
    (ready : ((read d.prepared).files? d.development.files rfl).isSome)
    (bij : Function.Bijective (inclusion pinned d.development.files.extension C).reduct) :
    Joint E d C M.val := by
  have h := (((read d.prepared).files? d.development.files rfl).get ready).down
  have ok : Justified (alignment t) (meaning t) d.development pinned :=
    Lem.Standard.Denotation.Whole.aligned h (fun _ h => h)
  exact ok.joint E cover C bij M

variable (isa : Bool)

include cover in
theorem mixed : Joint E (project isa) (fixed (start (project isa))) (runtime (start (project isa))) := by
  let d := project isa
  let M : (Development.Signature.mk (start d) (fixed (start d))).Model := ⟨_, rfl, fun _ h => h.elim⟩
  refine joint E cover d _ M ?_ ((pinned_bijective_iff _ _).mpr (.inr (fun _ h => h.1)))
  cases isa <;> decide +kernel

include cover in
theorem fold (C : Development.Contract (start (Curried.Examples.linked isa)).frag)
    (M : (Development.Signature.mk (start (Curried.Examples.linked isa)) C).Model) :
    Joint E (Curried.Examples.linked isa) C M.val := by
  refine joint E cover _ C M ?_ (no_install_bijective _ _ _ ?_)
  all_goals cases isa <;> decide +kernel

theorem mixed_goals (X : B.Mod (c.sig (project isa).development.world.frag))
    (solved : E.Solves (project isa).development.files.extension X)
    (inputs : permitted pinned (project isa).development.files.extension (fixed (start (project isa)))
      ((c.mod _ X).reduct (Lem.Standard.VerifiedTargets.includeImports (project isa).development.files.extension))) :
    ∀ row ∈ Target.goals c (project isa).development, (B.I.obj (c.sig _)).Sat X row.2 := by
  let b := (project isa).development
  have admitted := (E.admitted_iff _ _ _ X).mpr ⟨solved, inputs⟩
  have eq : c.mod _ X = runtime b.world :=
    Set.mem_singleton_iff.mp ((Set.ext_iff.mp (adapted_models b) _).mp admitted)
  apply (E.runtime_goals_at b X solved ((E.runtime_iff b X).mp eq).2).mpr
  have allClaims : b.obligations = b.claims.map Elaboration.Claim.obligation := by cases isa <;> lem_rfl
  have results : b.claims.all Elaboration.Claim.run := by cases isa <;> lem_rfl
  rw [allClaims]
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact (obligation_origin p.obligation).mp ((concrete_iff p).mpr (List.all_eq_true.mp results p hp))

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Examples.Proofs
