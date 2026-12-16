module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Counter.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Counter.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem proof_smul_counterOnce (π : FinPerm 𝔸) : π • counterOnce (𝔸 := 𝔸) Fml = counterOnce Fml := by
  have e : π • opA Fml (.inr .allocAt) (Val.num 0) =
      opA (𝔸 := 𝔸) Fml (.inr .allocAt) (Val.num 0) := smul_opA π _ _
  exact (smul_bind_of π (d' := fun l => incr Fml l) fun l => smul_incr π l).trans
    (congrArg (fun t => Tree.bind t fun l => incr Fml l) e)

namespace CounterFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

theorem proof_counterOnce_triple (C : CounterFam semR app Q J) (hmono : semR.Mono)
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    Protocols.ATriple semR app s (vstar (semR (app Q (Val.num 0))) J) (counterOnce Fml)
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} := by
  refine Protocols.ATriple.bind (M := fun l => vstar (atTok Fml 1 l Q) J) ?_
    ((Protocols.ATriple.allocAt hmono hprec (by rw [Val.supp_num]; exact Finset.empty_subset s)).frame
      C.mono) fun l => ?_
  · intro π _ l
    exact smul_incr π l
  · have hl : (l : 𝔸) ∈ s ∪ supp (𝔸 := 𝔸) (l : 𝔸) := Finset.mem_union_right _ (by
      rw [supp_name]
      exact Finset.mem_singleton_self _)
    exact (C.incr hmono hl).conseq subset_rfl (fun _ => subset_rfl) fun x V p hp => hp.1

end CounterFam

end Atomic

end RAV

end SSA
