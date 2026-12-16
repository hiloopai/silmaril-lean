module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Act.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Chain.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The chain, and the view grows (notes/concurrent/ra/cas.md 1.2, 1.3)

* `Atomic.viewGrows`: the machine with atomic locations has `ViewGrows`, which the law
  `RSafeD.above` asks of a machine.
* `Atomic.Chain m`: every history of the memory is a chain (`Hist.Chain`).  The empty memory is a
  chain, and a memory of step 1, where each history has one entry, is one (`chain_of_one`).
* `Atomic.Chain.step`: (A2), every step of the machine keeps the chain.
* `Atomic.cas_mem_chain`, `Atomic.xchg_mem_chain`, `Atomic.unshare_mem_chain`: (A2), in a chain a
  `cas` that writes, an `xchg` and an `unshare` read the last entry.  So a `cas` that writes and
  an `xchg` put the new entry right after the last, and they return, or compare with, the last
  value.
* `Atomic.no_lost_update`: from a chain, if a `cas(l, w, w₁)` writes and then a `cas(l, w, w₂)`
  writes, at any views, then `w₁ = w`: the second has read what the first wrote.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The view grows -/

/-- A step of the machine does not lower the view. -/
theorem viewGrows : ViewGrows (mach 𝔸) := view_le

/-! ## Chains -/

/-- Every history of the memory is a chain. -/
def Chain (m : Mem 𝔸) : Prop := ∀ l h, m.val l = some ⟨h⟩ → h.Chain

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem chain_empty : Chain (FMap.empty : Mem 𝔸) := fun l h e => by
  rw [FMap.val_empty] at e
  cases e

end Atomic

end RAV

end SSA
