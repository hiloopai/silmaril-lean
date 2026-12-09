module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs

@[expose] public section

/-! # Wax full target validation: proposal gating

Which post-3.0 proposals a construct uses is `Target.Proposal`, computed by the shared
target track (`Instr.ownProposals`, `exprProposals`, `Module.proposals`, …). This module
only adds the gate: a list of used proposals is admitted by an enabled-proposal predicate
`en` when every element is enabled (`Admits`). The checker is `admits`.

Upstream (`src/lib-utils/feature.ml` of ocsigen/wax `v0.3.0`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) gates only `custom-descriptors`; every other
proposal is always on. `Proposal.upstream cd` is that predicate, where `cd` is the value of
`-X custom-descriptors`. The compact import section is also gated upstream, but it is an
encoding choice (`Target.Encoding`), not a validation concern.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Upstream's gate: everything is on except custom descriptors, which follows `cd`. -/
def Proposal.upstream (cd : Bool) : Proposal → Bool
  | .customDescriptors => cd
  | _ => true

/-- A list of used proposals is admitted by the enabled-proposal predicate `en`. -/
def Admits (en : Proposal → Bool) (ps : List Proposal) : Prop := ∀ p ∈ ps, en p = true

/-- The executable gate. -/
def admits (en : Proposal → Bool) (ps : List Proposal) : Bool := ps.all en

/-- The first used proposal that `en` rejects, for error reporting. -/
def firstDisabled? (en : Proposal → Bool) (ps : List Proposal) : Option Proposal :=
  ps.find? (fun p => !en p)

end Silmaril.Wasm.Wax.Full.Validate
