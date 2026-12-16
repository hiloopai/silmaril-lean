module

public import Silmaril.SSA.BaseRuleRepair.Variant.Thms
public import Silmaril.SSA.BasePreservation.FixBeta.Thms

/-!
# Why the two inlined typings of variant simulation are extra assumptions

Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §§1.8–1.9.
We specialize the public `BasePreservation.FixBeta.Read` counterexample
to a simulation with the identity change of entry. The typing proofs
adapt the folded-read derivation, allowing a reassembled input record.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BaseRuleRepair

open Nom Ref SSA.Std SepAlg BasePreservation BasePreservation.Escape BasePreservation.FixBeta
open Invariant (finish loc)
open Silmaril.SSA.StoupRead (someZero)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- The invariant does not depend on the variant. Both loops take the exit immediately. -/
noncomputable def readVariant (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    LTyR (model 𝔸) [.unit, loc] finish := (Read.input 𝔸 .one).wk

end SSA.BaseRuleRepair
