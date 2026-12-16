module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Inst.Thms
public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Counter.Thms
public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCasUse.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/InstCounter.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.CASUse

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_counterFam :
    CounterFam (isem (𝔸 := 𝔸)) iapp IFam.counter (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) where
  step n V p hp := by
    obtain ⟨a, b, hj, ⟨-, rfl⟩, hb⟩ := hp
    obtain rfl : b = emp := hb
    obtain rfl := join_func hj (join_emp emp)
    rfl
  nat x hx := by
    cases x with
    | num n => exact ⟨n, rfl⟩
    | name a =>
      obtain ⟨V, p, hp⟩ := hx
      exact hp.elim
  mono := vpure_mono True

theorem proof_counter_precise (u : Val 𝔸) : RPrecise (isem (𝔸 := 𝔸)) (iapp IFam.counter u) := by
  cases u with
  | num n =>
    intro V z p p' hp hp' _ _
    obtain rfl : p = emp := hp
    obtain rfl : p' = emp := hp'
    rfl
  | name a => exact fun V z p p' hp _ _ _ => hp.elim

theorem proof_counterUse_triple_inst :
    Protocols.ATriple (isem (𝔸 := 𝔸)) iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) (counterUse (IFml 𝔸))
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} :=
  (proof_counterFam.counterUse_triple isem_mono proof_counter_precise).conseq subset_rfl
    (fun V p hp => by
      obtain ⟨-, rfl⟩ := hp
      exact ⟨emp, emp, join_emp emp, rfl, emp, emp, join_emp emp, ⟨trivial, rfl⟩, trivial, rfl⟩)
    fun _ _ => subset_rfl

end Atomic.CASUse

end RAV

end SSA
