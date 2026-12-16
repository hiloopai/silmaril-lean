module

public import Silmaril.SSA.BaseRuleRepair.Inlining.Defs
import Silmaril.Proofs.SSA.BaseRuleRepair.Inlining

/-!
# Why the two inlined typings of variant simulation are extra assumptions

Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §§1.8–1.9.
We specialize the public `BasePreservation.FixBeta.Read` counterexample
to a simulation with the identity change of entry. The typing proofs
adapt the folded-read derivation, allowing a reassembled input record.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Nom Ref SSA.Std SepAlg BasePreservation BasePreservation.Escape BasePreservation.FixBeta
open Invariant (finish loc)
open Silmaril.SSA.StoupRead (someZero)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- The common exit reads the specified address under the original contract. -/
theorem read_exit : Proven (.lab .tot (Read.out 𝔸) (Read.exit 𝔸) (Read.input 𝔸 .one)) :=
  Proofs.read_exit

/-- In particular, take the empty well-founded relation on unit. -/
theorem read_smaller (ρ : (model 𝔸).ty .unit → (model 𝔸).ty .unit → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    Proven (.lab .tot (.prod (Read.input 𝔸 .one).wk ((readVariant 𝔸).lower ρ hρ))
      (Read.body 𝔸).wk (readVariant 𝔸)) :=
  Proofs.read_smaller ρ hρ

/-- Both sides of the identity square are typed at the invariant, and
the square is derived in the full standard calculus. -/
theorem read_square :
    let L := (Read.input 𝔸 .one).prod (readVariant 𝔸).ex
    let t := Read.body 𝔸
    let x := t.ssubst (.pair (.fst .stoup) (.snd .stoup))
    Proven (.lab .part L t (readVariant 𝔸).ex) ∧ Proven (.lab .part L x (readVariant 𝔸).ex) ∧
      Proven (.eqLab L x t (readVariant 𝔸).ex) :=
  Proofs.read_square

/-- Both §4.1 conclusion endpoints are the typed loop. For the identity
change of entry, the two further inlined terms coincide and neither is typable,
even with an unconstrained grade in partial mode. -/
theorem inlining_failure :
    let s := Read.exit 𝔸
    let t := Read.body 𝔸
    let h : RTm (model 𝔸) [loc] finish (.lab finish) := .stoup
    let J := (readVariant 𝔸).ex
    Proven (.lab .tot J h J) ∧ Proven (.lab .tot (Read.out 𝔸) (h.ssubst (.fix s t)) J) ∧
      ¬ Proven (.lab .part (Read.out 𝔸) (t.ssubst (.pair s (.fix s t))) (J.set .none)) ∧
      ¬ Proven (.lab .part (Read.out 𝔸) (t.ssubst (.pair s (h.ssubst (.fix s t)))) (J.set .none)) :=
  Proofs.inlining_failure

end SSA.BaseRuleRepair
