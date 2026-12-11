module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Read

/-! # Input laws on the operand trees of the original script -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs
open Core Elaboration Standard.Denotation.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v}
variable {r : Elaboration.Rules} {want : Elaboration.Key → Bool}

/-- Works under any policy that controls the selected nominal jobs.
Check the actual history before appealing to pinned input semantics. -/
def pinned? (own : Written.Owns P r want) :
    Reconstruction.Whole.InstallReader (inputLaw Development.pinned (meaning P r.target)) (some r) :=
  fun hr i => do
    let ⟨ok⟩ ← install? own hr i
    if batch : Development.installs i.extension then
      return ⟨ok.elim fun x match_ => ⟨x, (pinned_iff x batch).mpr match_⟩⟩
    else none

theorem batch (i : Reconstruction.Whole.Installation (profile P t).install f s d p)
    (has : Development.installs f) (ok : (alignment P t).install i) :
    inputLaw Development.pinned (batchMeaning P t) i :=
  Proofs.batch i has ok

/-- Add primitive-input evidence without changing the operand trees
or the expression callback. Decline metadata-only installations. -/
def pinnedReader (a : Standard.Prepared t) (want : Elaboration.Key → Bool := fun _ => true) :
    Reconstruction.Whole.Reader
      (withInputLaw (alignment a.groups t) (batchMeaning a.groups t) Development.pinned)
      (some ((Written.rules a.groups t want).union a.rules rfl)) where
  expression := (reader a want).expression
  install hr i := do
    let ⟨ok⟩ ← (reader a want).install hr i
    if has : Development.installs i.extension then
      return ⟨ok.elim fun x m => ⟨x, m, batch x has m⟩⟩
    else none

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs
