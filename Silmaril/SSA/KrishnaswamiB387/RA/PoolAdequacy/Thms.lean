module

public import Silmaril.SSA.KrishnaswamiB387.RA.PoolAdequacy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.PoolAdequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]

variable (R : Over M Mem) {c : St 𝔸 S X × Views 𝔸} {m : Mem}

variable {R} {σ : St 𝔸 S X} {P : Set W} {Q : Set (X × W)}

/-- The triple with the frame kept gives the triple after erase: a memory whose erasure is
`h · g` is `p · g'` over it, and the erasure of `p' · g'` is `erase p' · g`. -/
theorem Over.PoolTripleF.poolTriple (ht : R.PoolTripleF σ P Q) : R.PoolTriple σ P Q :=
  Over.PoolTripleF.proof_poolTriple ht

theorem Over.PoolTripleTotalF.poolTripleTotal (ht : R.PoolTripleTotalF σ P Q) :
    R.PoolTripleTotal σ P Q :=
  ⟨ht.1.poolTriple, ht.2⟩

/-! ## A closed program -/

section Closed

variable {Fml : Type} [Nominal 𝔸 Fml] [Nonempty Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

/-- **A closed program that is safe at the states of `P` has, on the RA pool, the triples that it
has on the SC scheduler, with the frame kept**, for a postcondition with a finite support.  A run
that exits is, up to its names, a run that keeps the frame as a memory
(`safeRet_exits_frame`), and its erasure is a run of the SC scheduler, whose exit is as the SC
triple says (`Machine.Triple.exits`). -/
theorem safeRet_poolTripleF {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.Triple (run (St.init (Tree.forget c))) P Q) :
    R.PoolTripleF (St.init (Tree.forget c)) P Q :=
  proof_safeRet_poolTripleF hQ hs ht

/-- The same for the total triples. -/
theorem safeRet_poolTripleTotalF {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q) :
    R.PoolTripleTotalF (St.init (Tree.forget c)) P Q :=
  ⟨safeRet_poolTripleF hQ hs ht.1, (safeRet_poolTripleTotal hs ht).2⟩

end Closed

end RAV

end SSA
