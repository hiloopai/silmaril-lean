module

import Silmaril.Logic.Lem.Scheduling.Isolation.Standard
meta import Silmaril.Logic.Lem.Standard.Defs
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

run_elab do
  for name in [``Inference.forget_map, ``Inference.recover_map, ``Inference.check_map, ``Inference.check_map_eq,
      ``Resolved.embedding, ``Resolved.map, ``Resolved.check_extension, ``closed_files,
      ``hidden_scope, ``hidden_nameRules, ``hidden_layout, ``same_layout, ``jobs_perm, ``claim_term, ``claim_run, ``claim_same,
      ``Determined.global, ``after_jobs_perm, ``after_obligations_perm, ``after_run, ``parsed_perm,
      ``Standard.linkAfter_jobs_perm, ``Standard.linkAfter_run_eq] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation
