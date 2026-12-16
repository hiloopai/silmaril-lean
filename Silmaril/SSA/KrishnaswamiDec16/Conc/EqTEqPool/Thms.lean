module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeInf.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqPool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqPool.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Equality at a type is included in the equality of pools
(notes/concurrent/theorems.md (P7), (T2), (T4), (D12))

(P7) (`poolBridgeT`, `Conc/EqPoolBridgeInf.lean`), read at the two instances of `EqSem`: what holds
of equality at a type (`EqSem.ofTEq`) holds of the equality of pools (`EqSem.pool`).  So an equation
that is proved of `≈_T` is an equation of pools, with no hypothesis on pools.

* `TEqMono.poolRel`: two trees equal at a type, at postconditions that are monotone in the names
  known, are equal as pools: both are safe and their pools show the same.
* `CEqJ.holds_pool_of_teq`: an equation that holds of equality at a type holds of the equality of
  pools.
* `TEqAt.teq_univ`: equality at a type, at the postcondition that has every result.
* `TEqAt.poolEqAt`: the pools of two regions equal at a type show the same at each part of the
  precondition.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {P : CAssnD16 T Γ}

/-- Two regions equal at a type are equal at the postcondition that has every result. -/
theorem TEqAtD16.teq_univ {r r' : CTmD16 T Γ l .reg} (h : TEqAtD16 L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 :=
  (h γ q hq D hD hqD).weaken subset_rfl (fun _ _ _ _ _ => trivial) fun _ _ _ => subset_rfl

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P7), at each postcondition.**  Two trees equal at a type, at postconditions that are
monotone in the names known, are equal as pools: both are safe, and their pools show the same. -/
theorem TEqMonoD16.poolRel {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMonoD16 T Q Sp D c c' p) : PoolRelD16 T Q Sp D c c' p :=
  TEqMonoD16.proof_poolRel hE hI hW1 hL h

/-- **An equation that holds of equality at a type holds of the equality of pools.** -/
theorem CEqJD16.holds_pool_of_teq {j : CEqJD16 T} (h : j.Holds (EqSemD16.ofTEq T hE hI hW1)) :
    j.Holds (EqSemD16.pool T hE hI hW1 hL) :=
  CEqJD16.proof_holds_pool_of_teq hE hI hW1 hL h

/-- **(P7) for regions.**  The pools of two regions equal at a type show the same, at each part
of the precondition. -/
theorem TEqAtD16.poolEqAt {r r' : CTmD16 T Γ l .reg} (h : TEqAtD16 L r r' P) : PoolEqAtD16 r r' P :=
  fun _ _ hq _ hD hqD =>
    have e := poolBridgeTD16 T hL hE hI hW1 (h.teq_univ hq hD hqD)
    ⟨e.1.shows, e.2.shows⟩

end Ref

end SSA
