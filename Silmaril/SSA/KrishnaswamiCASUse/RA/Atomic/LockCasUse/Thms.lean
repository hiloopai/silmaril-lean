module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCasUse.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCASUse.RA.Atomic.LockCasUse

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockCasUse.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem smul_casTail (π : FinPerm 𝔸) (k c : 𝔸) :
    π • casTail Fml k c = casTail Fml (π k) (π c) :=
  proof_smul_casTail π k c

omit [Infinite 𝔸] in
theorem smul_casLock (π : FinPerm 𝔸) (c : 𝔸) : π • casLock Fml c = casLock Fml (π c) :=
  proof_smul_casLock π c

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}
  (S : FlipSem semR app)

include S

/-- The lock is taken by `cas`, the cell is read, the lock is given back. -/
theorem casTail_triple {q : ℚ} {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k (S.fam c)) (casTail Fml k c)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_casTail_triple S hk hc

/-- From `∃b ∈ {0, 1}. c ↦ b`: the lock is made, and used. -/
theorem casLock_triple {c : 𝔸} (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (casLock Fml c)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_casLock_triple S hc

/-- **`lock_cas_use`.**  `{ emp } lock_cas_use() { r. r = 0 ∨ r = 1 }`. -/
theorem lockCasUse_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (lockCasUse Fml)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_lockCasUse_triple S

end FlipSem

end Atomic

end RAV

end SSA
