module

public import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Closed.Thms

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

/-- **The triple of the RA pool on `σ`, with the frame kept**: from a memory `p · g` at a view that
is current for `p`, with the erasure of `p` in `P`, no run of the RA pool faults, and each exit
is an outcome `νB. (x, p' · g)` with `B` avoiding `g` and `Q`, and `(x, erase p')` in `Q`.  The
frame `g` is the same memory at the exit: its histories, the views of its messages and its names
are as they were. -/
def Over.PoolTripleF (σ : St 𝔸 S X) (P : Set W) (Q : Set (X × W)) : Prop :=
  ∀ (V : RA.View 𝔸) (p g m : Mem), R.erase p ∈ P → R.Cur V p → Join p g m →
    ¬ RPoolFaults R.MR (σ, Views.init V) m ∧
    ∀ B x m', RPoolExits R.MR (σ, Views.init V) m B x m' →
      ∃ B₁ x₁ p' m₁, Res.mk B (x, m') = Res.mk B₁ (x₁, m₁) ∧
        Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧ Join p' g m₁ ∧ (x₁, R.erase p') ∈ Q

/-- The total triple of the RA pool with the frame kept: moreover no run diverges and none ends
in a deadlock. -/
def Over.PoolTripleTotalF (σ : St 𝔸 S X) (P : Set W) (Q : Set (X × W)) : Prop :=
  R.PoolTripleF σ P Q ∧ ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
    ¬ RPoolDiverges R.MR (σ, Views.init V) m ∧ ¬ RPoolDeadlocks R.MR (σ, Views.init V) m

end RAV

end SSA
