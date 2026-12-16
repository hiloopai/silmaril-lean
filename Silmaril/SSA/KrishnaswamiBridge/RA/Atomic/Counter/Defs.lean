module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.Counter.Thms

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

variable (Fml) in
/-- `let l = alloc_at(0); incr(l)`. -/
noncomputable def counterOnce : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inr .allocAt) (Val.num 0)) fun l => incr Fml l

variable (Fml) in
/-- `let c = alloc(0); let l = alloc_at(0); incr(l)`: the cell `c` is what the increment gives to
the counter. -/
noncomputable def countUse : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 0)) fun _ => counterOnce Fml

end Atomic

end RAV

end SSA
