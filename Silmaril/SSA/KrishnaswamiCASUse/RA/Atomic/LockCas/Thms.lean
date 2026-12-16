module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCas.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCASUse.RA.Atomic.LockCas

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockCas.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem casCont_funSupports (s : Set 𝔸) : FunSupports s (casCont 𝔸 Fml) :=
  proof_casCont_funSupports s

theorem lockCasBody_funSupports (k : 𝔸) :
    FunSupports (↑({k} : Finset 𝔸) : Set 𝔸) (lockCasBody Fml k) :=
  proof_lockCasBody_funSupports k

omit [Infinite 𝔸] in
/-- `lock_at` by `cas` is equivariant. -/
theorem smul_lockAtCas (π : FinPerm 𝔸) (k : 𝔸) : π • lockAtCas Fml k = lockAtCas Fml (π k) :=
  proof_smul_lockAtCas π k

omit [Infinite 𝔸] in
theorem supports_lockAtCas {k : 𝔸} {D : Finset 𝔸} (hk : k ∈ D) :
    Supports (↑D : Set 𝔸) (lockAtCas Fml k) := fun π hπ => by
  rw [smul_lockAtCas, hπ k hk]

namespace LockFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

/-- **`lock_at` by `cas`.**  `{ at_q(k, Q) } repeat { cas(k, 0, 1) = ιr () } { at_q(k, Q) ∗ J }`.
The invariant of the loop is the token. -/
theorem lockCas (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k Q) (lockAtCas Fml k) fun _ =>
      vstar (atTok Fml q k Q) J :=
  proof_lockCas L hmono hk

end LockFam

end Atomic

end RAV

end SSA
