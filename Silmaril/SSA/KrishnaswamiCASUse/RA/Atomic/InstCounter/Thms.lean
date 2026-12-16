module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Inst.Thms
public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Counter.Thms
public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCasUse.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCASUse.RA.Atomic.InstCounter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/InstCounter.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

/-!
# The counter and the lock by `cas` at the instance (notes/concurrent/ra/cas.md 7.3, 7.5)

At the instance of `RA/Atomic/Inst.lean`, the family `counter` is the family of a counter with
`J = emp` (`counterFam`): the plain counter of 7.3.  So the triple of `incr` applies to something,
and a closed program that makes a counter and increments it twice does not fault and returns a
number.  The same for the lock taken by `cas`.

* `counterFam : CounterFam isem iapp IFam.counter emp`; `counter_precise`.
* `counterUse_not_faults`, `counterUse_exits_nat`.
* `lockCasUse_not_faults`, `lockCasUse_exits_bit`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.CASUse

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The hypotheses of the counter are met**, with `J = emp`: `counter(n)` is the empty part at
each number, and nothing at a name. -/
theorem counterFam :
    CounterFam (isem (𝔸 := 𝔸)) iapp IFam.counter (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) :=
  proof_counterFam

/-- Each formula of the family of the counter is precise. -/
theorem counter_precise (u : Val 𝔸) : RPrecise (isem (𝔸 := 𝔸)) (iapp IFam.counter u) :=
  proof_counter_precise u

/-- The triple of `counter_use` at the instance, from the empty part. -/
theorem counterUse_triple_inst :
    Protocols.ATriple (isem (𝔸 := 𝔸)) iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) (counterUse (IFml 𝔸))
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} :=
  proof_counterUse_triple_inst

/-- **`counter_use` does not fault.** -/
theorem counterUse_not_faults (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (mach 𝔸) (St.init (Tree.forget (counterUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V)
      m :=
  closed_not_faults counterUse_triple_inst m V

/-- **`counter_use` returns a number.** -/
theorem counterUse_exits_nat {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.forget (counterUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V) m N x V' m') :
    ∃ n : ℕ, x = Val.num n := by
  obtain ⟨N₁, x₁, V₁, m₁, p₁, heq, n, hn⟩ := closed_exits counterUse_triple_inst hx
  exact ⟨n, num_of_res heq hn⟩

/-- **`lock_cas_use` does not fault.** -/
theorem lockCasUse_not_faults (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (mach 𝔸) (St.init (Tree.forget (lockCasUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V)
      m :=
  closed_not_faults (flipSem (𝔸 := 𝔸)).lockCasUse_triple m V

/-- **`lock_cas_use` returns a bit.** -/
theorem lockCasUse_exits_bit {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.forget (lockCasUse (𝔸 := 𝔸) (IFml 𝔸))), Views.init V) m N x V' m') :
    x = Val.num 0 ∨ x = Val.num 1 := by
  obtain ⟨N₁, x₁, V₁, m₁, p₁, heq, hb⟩ := closed_exits (flipSem (𝔸 := 𝔸)).lockCasUse_triple hx
  exact bit_of_res heq hb

end Atomic.CASUse

end RAV

end SSA
