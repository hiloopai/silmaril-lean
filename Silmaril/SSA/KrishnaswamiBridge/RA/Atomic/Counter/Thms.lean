module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Counter.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.RA.Atomic.Counter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Counter.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem smul_counterOnce (π : FinPerm 𝔸) : π • counterOnce (𝔸 := 𝔸) Fml = counterOnce Fml :=
  proof_smul_counterOnce π

namespace CounterFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

/-- **One increment of a new counter.**  `{ Q(0) ∗ J } let l = alloc_at(0); incr(l) { x. x ∈ ℕ }`,
when each `Q(u)` is precise. -/
theorem counterOnce_triple (C : CounterFam semR app Q J) (hmono : semR.Mono)
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    Protocols.ATriple semR app s (vstar (semR (app Q (Val.num 0))) J) (counterOnce Fml)
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} :=
  proof_counterOnce_triple C hmono hprec

end CounterFam

end Atomic

end RAV

end SSA
