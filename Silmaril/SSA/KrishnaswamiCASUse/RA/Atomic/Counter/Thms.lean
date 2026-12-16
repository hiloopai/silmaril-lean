module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Counter.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCASUse.RA.Atomic.Counter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Counter.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem smul_incrBody (π : FinPerm 𝔸) (l : 𝔸) (x : Val 𝔸) :
    π • incrBody Fml l x = incrBody Fml (π l) (π • x) :=
  proof_smul_incrBody π l x

omit [Infinite 𝔸] in
theorem incrBody_funSupports {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D) :
    FunSupports (↑D : Set 𝔸) (incrBody Fml l) :=
  proof_incrBody_funSupports hl

omit [Infinite 𝔸] in
theorem smul_incr (π : FinPerm 𝔸) (l : 𝔸) : π • incr Fml l = incr Fml (π l) :=
  proof_smul_incr π l

omit [Infinite 𝔸] in
theorem supports_incr {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D) :
    Supports (↑D : Set 𝔸) (incr Fml l) :=
  proof_supports_incr hl

namespace CounterFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

/-- **`incr`.**  `{ at_q(l, Q) ∗ J } incr(l) { x. x ∈ ℕ ∧ at_q(l, Q) }`.  The invariant of the loop
is `at_q(l, Q) ∗ J`, and the value expected is a number. -/
theorem incr (C : CounterFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {l : 𝔸} (hl : l ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q l Q) J) (incr Fml l) fun x V =>
      {p | (∃ n : ℕ, x = Val.num n) ∧ p ∈ atTok Fml q l Q V} :=
  proof_incr C hmono hl

end CounterFam

namespace CounterFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

/-- **Two increments of a new counter.**  `{ Q(0) ∗ J ∗ J } counter_use() { x. x ∈ ℕ }`, when
each `Q(u)` is precise. -/
theorem counterUse_triple (C : CounterFam semR app Q J) (hmono : semR.Mono)
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    Protocols.ATriple semR app s (vstar (semR (app Q (Val.num 0))) (vstar J J)) (counterUse Fml)
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} :=
  proof_counterUse_triple C hmono hprec

end CounterFam

end Atomic

end RAV

end SSA
