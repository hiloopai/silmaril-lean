module

public import Silmaril.SSA.Krishnaswami9BA.RA.Forward.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Forward

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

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

/-- A step of the pool with its parts, whose names avoid the names known, keeps the pool good. -/
theorem GoodKept.of_step {σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N F : Finset 𝔸}
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    GoodKept M sem g D σ (D ∪ N ∪ F) σ' :=
  GoodKept.proof_of_step hst hd

theorem PoolKeeps.refl : PoolKeeps M sem g t₀ D σ D σ :=
  PoolKeeps.proof_refl

theorem PoolKeeps.trans {D₁ D₂ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    (h : PoolKeeps M sem g t₀ D σ D₁ σ₁) (h' : PoolKeeps M sem g t₀ D₁ σ₁ D₂ σ₂) :
    PoolKeeps M sem g t₀ D σ D₂ σ₂ :=
  PoolKeeps.proof_trans h h'

/-- A step of the pool with its parts after which its thread is in the pool. -/
theorem PoolKeeps.of_step {σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N F : Finset 𝔸}
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D) (hs : t ∈ σ'.pool.dom) :
    PoolKeeps M sem g t₀ D σ (D ∪ N ∪ F) σ' :=
  PoolKeeps.proof_of_step hst hd hs

/-- A thread of the pool that has ended leaves the pool, by a step that the RA pool does not
see. -/
theorem RInv.leave9BA {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ) {t : 𝔸}
    {tc : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (tc, p))
    (he : Ended (Tree.forget tc)) :
    ∃ D' σ', RInv R sem t₀ g D' c m σ' ∧ σ'.pool = σ.pool.erase t ∧
      GoodKept M sem g D σ D' σ' :=
  RInv.proof_leave9BA hI ht he

/-- **A step of the RA pool keeps the invariant.**  A step of the RA pool from a related
configuration, whose names avoid the names known, goes to a related configuration: the pool
with its parts takes the step, after the child has left it at a `join`, and the views after the
step are current for the new parts. -/
theorem RInv.forward9BA {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInv R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') (hd : Disjoint B D) :
    ∃ D' σ', RInv R sem t₀ g D' c' m' σ' ∧ PoolKeeps M sem g t₀ D σ D' σ' :=
  RInv.proof_forward9BA hI hs hd

end RAV

end SSA
