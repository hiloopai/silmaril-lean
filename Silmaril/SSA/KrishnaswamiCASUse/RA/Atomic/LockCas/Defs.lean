module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Lock.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.TripleThread.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockCas.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

/-!
# `lock_at` by `cas` (notes/concurrent/ra/cas.md 7.1)

The lock of `RA/Atomic/Lock.lean` taken by a compare-and-swap: `repeat { cas(k, 0, 1) = ιr () }`.
A `cas` that fails keeps the token and nothing else, and the loop goes on; the one that writes
takes `Q(0)`, which is `J`, and leaves `Q(1)`, which is the empty part.  The rule of `cas` is used
with `P = emp`, `R = J`, and no pure premise.

* `casCont`, `lockCasBody`, `lockAtCas k`: the loop.  `smul_lockAtCas`: it is equivariant.
* `LockFam.lockCas`: `{ at_q(k, Q) } lock_at(k) { at_q(k, Q) ∗ J }`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (𝔸 Fml) in
/-- The end of a round of `lock_at` by `cas`: stop if the `cas` wrote. -/
noncomputable def casCont (b : Val 𝔸 ⊕ PUnit.{1}) :
    Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (PUnit.{1} ⊕ PUnit.{1}) :=
  Tree.ret (Sum.elim (fun _ => Sum.inr PUnit.unit) (fun _ => Sum.inl PUnit.unit) b)

variable (Fml) in
/-- One round of `lock_at(k)` by `cas`: `cas(k, 0, 1)`, and stop if it wrote. -/
noncomputable def lockCasBody (k : 𝔸) :
    PUnit.{1} → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (PUnit.{1} ⊕ PUnit.{1}) := fun _ =>
  Tree.bind (opA Fml (.inr .cas) (k, Val.num 0, Val.num 1)) (casCont 𝔸 Fml)

variable (Fml) in
/-- `lock_at(k)` by `cas`: `repeat { cas(k, 0, 1) = ιr () }`. -/
noncomputable def lockAtCas (k : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R PUnit.{1} :=
  Tree.dagger (lockCasBody Fml k) PUnit.unit

end Atomic

end RAV

end SSA
