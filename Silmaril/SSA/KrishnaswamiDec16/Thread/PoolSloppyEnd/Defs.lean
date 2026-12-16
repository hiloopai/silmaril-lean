module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyAbsorb.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyEnd.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# What the proof of the push needs of the first segment

* `seg_tok`: along the first segment of a thread its run token stays.
* `TEq.pool_end_link`: **(P7) at the end of the first segment, with a link.**  Where the thread of
  the pool of `c` is at an end of its first segment, the pool of `c'` comes, renamed, to the same
  pool with its thread at the same exit, or at a thread node in `≈_T` with that of the first.
* `budUp_sim`, `seg_marks_cases`: at a state of `F` the budget does not matter and every move may
  be marked; so an infinite run of the first segment of a thread beside `E.sloppy`, with its steps
  as moves, is an infinite run of the segment, or comes to a state of `F` at which the segment
  diverges.
* `gsys_get_mono`: along a run the names of a thread grow.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable (M sem E F) in
/-- Two states of a thread beside `E.sloppy` at a state of `F`, the same but for the budget. -/
def BudUp (v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q) : Prop :=
  F v.2.2.2.2.2.2 ∧ v'.1 = v.1 ∧ v'.2.1 = v.2.1 ∧ v'.2.2.2 = v.2.2.2

end Pool

end SSA
