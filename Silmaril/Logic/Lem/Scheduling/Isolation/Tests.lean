module

import Silmaril.Logic.Lem.Scheduling.Isolation.Check
meta import Silmaril.Logic.Lem.Scheduling.Isolation.Check
meta import Lean.Util.CollectAxioms

/-! # Independent clients with a common import and separate shadowing -/

namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation

private def base := ("base.lem", "val flag : bool let {hol} flag = true let {isabelle} flag = false")
private def left := ("left.lem", "open import Base let local_value = false assert test : flag")
private def right := ("right.lem", "import Base module M = Base let flag = true assert test : M.flag")

-- Both clients introduce a fresh global before their claim. Reordering
-- changes the allocation order. Only switching targets changes the answers.
private def run (t : Surface.Target) (ss : Sources) : Option (List String × Bool × Bool) :=
  match Standard.linkSources t [base] with
  | .error _ => none
  | .ok d =>
    match Standard.linkAfter d ss with
    | .error _ => none
    | .ok c =>
      match c.development.claim? ["Left", "test"], c.development.claim? ["Right", "test"] with
      | some l, some r => some (c.development.order.map (·.filename), l.run, r.run)
      | _, _ => none

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let b := t == .hol
  run t [left, right] == some (["base.lem", "left.lem", "right.lem"], b, b) &&
  run t [right, left] == some (["base.lem", "right.lem", "left.lem"], b, b)

-- An extra open does not grant access to an unimported sibling.
#guard !(Standard.linkSources .hol [base, right,
  ("left.lem", "import Base open Right assert test : flag")]).isOk

private def client := ("left.lem",
  "open import Base let keep x = x let chosen = keep flag let again = keep chosen assert test : keep again")
private def keys : List Key := [["Left", "keep"], ["Left", "chosen"], ["Left", "again"]]

-- Test the certificates against actual allocations. The claims use two
-- newly checked values and instantiate a newly generalized function.
private def compare (t : Surface.Target) : Option (Bool × Bool × List Bool) :=
  match Standard.linkSources t [base] with
  | .error _ => none
  | .ok a =>
    match l : Standard.linkAfter a [client, right], r : Standard.linkAfter a [right, client] with
    | .ok b, .ok c =>
      if found : (b.development.claim? ["Left", "test"]).isSome ∧ (c.development.claim? ["Left", "test"]).isSome then
        let x := Shallow.namedClaim b.development _ found.1
        let y := Shallow.namedClaim c.development _ found.2
        let checks := [keys, [], keys.take 2, keys.reverse, keys ++ keys].map fun ks =>
          (Standard.sameClaim? l r x y ks 32).isSome
        let idScheme : Core.Scheme := ⟨1, .arr (.param 0) (.param 0)⟩
        match Shallow.value? b.development ["Left", "keep"] idScheme,
            Shallow.value? c.development ["Left", "keep"] idScheme with
        | some f, some g =>
          let poly := (Standard.sameValue? l r f g (keys.take 1) 32).isSome
          some (x.claim.run, y.claim.run, poly :: checks)
        | _, _ => none
      else none
    | _, _ => none

#guard [Surface.Target.hol, .isabelle].all fun t =>
  compare t == some (t == .hol, t == .hol, [true, true, false, false, false, false])

-- A legal schedule alone is insufficient. This client imports another new file.
#guard match Standard.linkSources .hol [base] with
  | .error _ => false
  | .ok a =>
    let ss := [right, ("left.lem", "import Right assert test : Right.flag")]
    match Standard.linkAfter a ss with
    | .error _ => false
    | .ok b => (Standard.sharedAfter? a b b [["Right", "flag"]] 32).isNone

run_elab do
  for name in [``Inference.forget_map, ``Inference.recover_map, ``Inference.check_map, ``Inference.check_map_eq,
      ``Resolved.embedding, ``Resolved.map, ``Resolved.check_extension, ``closed_files,
      ``hidden_scope, ``hidden_nameRules, ``hidden_layout, ``same_layout, ``jobs_perm, ``claim_term, ``claim_run, ``claim_same,
      ``Determined.global, ``after_jobs_perm, ``after_obligations_perm, ``after_run, ``parsed_perm,
      ``Standard.linkAfter_jobs_perm, ``Standard.linkAfter_run_eq, ``ScopeMap.resolve, ``ScopeMap.claim_term,
      ``unique_of_single, ``named_job_eq, ``recorded_of_signed, ``definition_at, ``shared_models, ``shared_runtime, ``compare_claims,
      ``compare_values, ``after_shared_runtime, ``after_value_eq, ``after_shared_run, ``Standard.linkAfter_value_heq,
      ``Standard.linkAfter_shared_run_eq, ``Standard.sameClaim?, ``Standard.sameValue?] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation
