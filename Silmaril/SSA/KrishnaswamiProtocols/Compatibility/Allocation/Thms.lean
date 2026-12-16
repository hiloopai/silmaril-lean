module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.Compatibility.Allocation

/-!
# Reusing a proof with the earlier allocation rule

Silmaril compatibility proofs for Neel Krishnaswami’s `ssa-v2` at `bed92cca`
and `1e57f9a6`, `lean/SSA/RA/Atomic/{Clauses,Triple}.lean`.
-/

public section

namespace SSA.RAV.Atomic

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

/-- Use the same precise family and resource split at every fresh location and timestamp.
Its names already belong to `D`, so the continuation's name set is unchanged. -/
theorem Protocols.allocAtHolds.of_fixed {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (h : allocAtHolds599 semR app v D V p K) : Protocols.allocAtHolds semR app v D V p K :=
  Protocols.allocAtHolds.proof_of_fixed h

/-- The old safety relation is a post-fixed point for the revised clauses,
including at fork nodes and for infinite trees. -/
theorem Protocols.ASafe.of_fixed {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X}
    {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (h : ASafe599 semR app Q Sp D V c p) : Protocols.ASafe semR app Q Sp D V c p :=
  Protocols.ASafe.proof_of_fixed h

/-- Any earlier atomic triple remains valid with the same precondition, tree and postcondition. -/
theorem Protocols.ATriple.of_fixed {X : Type} [Nominal 𝔸 X] {s : Finset 𝔸}
    {A : VAssn 𝔸 Fam Fml} {B : X → VAssn 𝔸 Fam Fml}
    {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (h : SSA.RAV.Atomic.ATriple semR app s A c B) :
    Protocols.ATriple semR app s A c B :=
  fun D V p hs hV hp => Protocols.ASafe.of_fixed (h D V p hs hV hp)

end SSA.RAV.Atomic
