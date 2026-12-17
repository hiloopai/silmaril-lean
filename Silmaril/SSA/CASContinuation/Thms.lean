module

public import Silmaril.SSA.CASContinuation.Defs
public import Silmaril.SSA.CASContinuation.Source.Thms
import Silmaril.Proofs.SSA.CASContinuation.Names

/-! Outcome erasure and stale timestamps on the atomic scheduler of
Neel Krishnaswami's *ssa-v2*. -/

public section
namespace SSA.CASContinuation

open Nom RAV CASChoice
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {c d : CASChoice.Pool A X × Views A} {v w : Views A} {V U : RA.View A}
    {m n : Mem A} {G B : Finset A} {b : Bit}

/-- Equality using the exact outcome map of RA contextual adequacy. -/
theorem Same.observed (h : Same c m d n) : observed c m = observed d n :=
  Proofs.observed_eq h

/-- Fresh allocations may reuse names, but cannot introduce a free name. -/
theorem Returns.support {z : Res A (X × Heap A)} (h : Returns c m z) :
    supp z ⊆ supp (𝔸 := A) (c, m) :=
  Proofs.returns_supp h

/-- Dead timestamps cannot distinguish any subsequent pool, even with
forks, locks, fresh allocations, ghost observations or unsafe code. -/
theorem garbage (σ : CASChoice.Pool A X) (p : ViewsEq G v w) (e : MemEq G m n) :
    Same (σ, v) m (σ, w) n :=
  Proofs.same ⟨rfl, p, e⟩

/-- After any complete CAS choice, restart any pool with its main view.
The comparison uses the original view, as returned by primitive choice. -/
theorem after_cas (run : RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n)
    (σ : CASChoice.Pool A X) : Same (σ, Views.init U) n (σ, Views.init V) m :=
  Proofs.after_cas run σ

end SSA.CASContinuation
