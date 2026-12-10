module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Imports
public import Silmaril.Logic.Lem.Directives.Linker.Output.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A second spelling in a standard continuation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples

open Directives.Linker
open scoped Shallow

def suffix := lem_files% ["extra.lem" => "import List
declare ascii_rep function List.cons = `push`
declare {hol} rename function push = prepend
declare compile_message push = \"list constructor\"
val both : ((bool -> list bool -> list bool) -> (nat -> list nat -> list nat) -> bool) -> bool
let both observe = observe List.cons push"]

def resumed (isa : Bool) := suffix.resume (project isa) (by cases isa <;> decide +kernel)

variable (isa : Bool)

theorem after : linkAfter (project isa) _ = .ok (resumed isa) :=
  suffix.resume_ok _ (by cases isa <;> decide +kernel)

def push := (Shallow.value? (resumed isa).development ["Extra", "push"] Recursion.Spine.Cons.scheme).get
  (by cases isa <;> decide +kernel)

theorem push_key : (push isa).key = (cons isa).key := by cases isa <;> lem_rfl

def rows := (Shallow.success (Output.ofBuild (resumed isa).development)
  (by cases isa <;> decide +kernel)).val

/-- Names before backend allocation. The foreign operator is a separate job. -/
theorem display_name (ascii : Bool) :
    Output.identifier (rows isa).val (target isa) ⟨.function, (push isa).key⟩ ascii =
      some ⟨[Output.moduleName (target isa) "List",
        if ascii then "push" else if isa then "::" else "prepend"], ascii⟩ := by
  cases isa <;> cases ascii <;> lem_rfl

/-- Canonical occurrences in the saved client body, before expansion.
Fail if even one occurrence has no known identity. -/
def namedUses {t reg w fs} (b : Elaboration.Build t reg w fs) (k : Elaboration.Key) :
    Option (List (Elaboration.Key × List (Core.Ty 0))) := do
  let saved ← b.world.bodyAt k
  let ids := b.files.extension.trackKeys (fun _ _ => none)
  if h : saved.scheme.arity = 0 then
    let xs ← (Lem.ToHOL.refs saved.term).mapM fun r => instance? ids (d := 0) (.global r)
    return cast (congrArg (fun n => List (Elaboration.Key × List (Core.Ty n))) h) xs
  else none

def uses := namedUses (resumed isa).development ["Extra", "both"]

theorem instances : uses isa = some
    [(["List", "::"], [.bool]), (["List", "::"], [.nat])] := by cases isa <;> lem_rfl

theorem messages : (uses isa).map (fun xs => Output.warnings (rows isa).val (xs.map Prod.fst)) =
    some [(["List", "::"], "list constructor")] := by rw [instances]; cases isa <;> lem_rfl

open HOL4.FromLem
attribute [local irreducible] resumed project

private theorem public_cons (δ : Core.TyEnv 1) : (cons false).apply δ = List.cons :=
  eq_of_heq ((import_value (cons false) δ).symm.trans (heq_of_eq (cons_value false δ)))

/-- Check each occurrence at its own instance, using the *earlier*
link's constructor. There is no assumption about the other instance. -/
theorem push_check {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O} {plan : Mapping.Plan}
    (v : Mapping.Visible plan (resumed false).development.world B S Recursion.Spine.Cons.scheme)
    (key : v.route.source = ["List", "::"]) (a : Core.Ty 0) (N : HOL4.Model S) :
    let w := (resumed false).development.world
    letI := w.types
    let τ := fun _ : Fin 1 => (HOL4.FromLem.ty B a).subst (Fin.elim0 : Fin 0 → HOL4.Ty O 0)
    AgreesAt (Mapping.link plan w B S) (w.runtime.reduct (Mapping.forget plan w B S))
      N Fin.elim0 ⟨_, v, fun _ => a⟩ ↔
        HEq (N.value _ _ v.declared τ) (@List.cons (params N.families τ 0).carrier) := by
  intro w τ
  have h := hol4_after_iff (after false) (cons false) (push false) (push_key false).symm v
    (key.trans ((push_key false).trans (canonical false)).symm) (fun _ => a) N Fin.elim0
  exact h.trans (iff_of_eq (congrArg (HEq (N.value _ _ v.declared τ)) (public_cons (params N.families τ))))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples
