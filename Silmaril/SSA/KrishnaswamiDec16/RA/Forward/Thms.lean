module

public import Silmaril.SSA.KrishnaswamiDec16.RA.CurStep.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Forward

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A step of the RA pool keeps the invariant (notes/concurrent/ra/plan.md R5c)

* `RInv.leave`: a thread of the pool that has ended leaves it, by a step that the RA pool does not
  see; the views and the memory do not change.
* `RInv.forward`: **a step of the RA pool whose names avoid the names known goes to a related
  configuration.**  The erased step is a step of the SC pool, so the pool with its parts follows
  it as in `Pool.Rel.forward`; the proof here has the step of each kind with the products of its
  parts (`RA/Can.lean`), and the views are current after it by `RA/CurStep.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- A thread of the pool that has ended leaves the pool, by a step that the RA pool does not
see. -/
theorem RInv.leave {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ) {t : 𝔸}
    {tc : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (tc, p))
    (he : Ended (Tree.forget tc)) :
    ∃ D' σ', RInv R sem t₀ g D' c m σ' ∧ σ'.pool = σ.pool.erase t :=
  RInv.proof_leave hI ht he

/-- **A step of the RA pool keeps the invariant.**  A step of the RA pool from a related
configuration, whose names avoid the names known, goes to a related configuration: the pool
with its parts takes the step, after the child has left it at a `join`, and the views after the
step are current for the new parts. -/
theorem RInv.forward {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInv R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') (hd : Disjoint B D) :
    ∃ D' σ', RInv R sem t₀ g D' c' m' σ' :=
  RInv.proof_forward hI hs hd

end RAV

end SSA
