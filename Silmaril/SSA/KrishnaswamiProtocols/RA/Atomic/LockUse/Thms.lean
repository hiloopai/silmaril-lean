module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.LockUse.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.LockUse

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockUse.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem smul_useTail (π : FinPerm 𝔸) (k c : 𝔸) :
    π • useTail Fml k c = useTail Fml (π k) (π c) :=
  proof_smul_useTail π k c

omit [Infinite 𝔸] in
theorem supports_useTail {k c : 𝔸} {D : Finset 𝔸} (hk : k ∈ D) (hc : c ∈ D) :
    Supports (↑D : Set 𝔸) (useTail Fml k c) :=
  proof_supports_useTail hk hc

omit [Infinite 𝔸] in
theorem smul_useBody (π : FinPerm 𝔸) (k c : 𝔸) :
    π • useBody Fml k c = useBody Fml (π k) (π c) :=
  proof_smul_useBody π k c

omit [Infinite 𝔸] in
theorem smul_useLock (π : FinPerm 𝔸) (c : 𝔸) : π • useLock Fml c = useLock Fml (π c) :=
  proof_smul_useLock π c

/-! ## The triples -/

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}
  (S : FlipSem semR app)

include S

/-- The unlock, and the result. -/
theorem useEnd_triple {q : ℚ} {k c : 𝔸} {r : Val 𝔸} (hr : r = Val.num 0 ∨ r = Val.num 1)
    (hk : k ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q k (S.fam c)) (bitAt Fam Fml c)) (useEnd Fml k r)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_useEnd_triple S hr hk

/-- The lock is taken, the cell is read, the lock is given back. -/
theorem useTail_triple {q : ℚ} {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k (S.fam c)) (useTail Fml k c)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_useTail_triple S hk hc

/-- The lock is used twice. -/
theorem useBody_triple {q : ℚ} {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k (S.fam c)) (useBody Fml k c)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_useBody_triple S hk hc

/-- From `∃b ∈ {0, 1}. c ↦ b`: the lock is made, and used. -/
theorem useLock_triple {c : 𝔸} (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (useLock Fml c)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_useLock_triple S hc

/-- **`lock_use`.**  `{ emp } lock_use() { r. r = 0 ∨ r = 1 }`: the program is RA-safe from the
empty part, and its result is a bit. -/
theorem lockUse_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (lockUse Fml)
      fun x _ => {_p | x = Val.num 0 ∨ x = Val.num 1} :=
  proof_lockUse_triple S

end FlipSem

end Atomic

end RAV

end SSA
