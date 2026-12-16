module

public import Silmaril.SSA.KrishnaswamiB387.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]

/-! ## Runs that end in a deadlock -/

variable (R : Over M Mem) {c : St 𝔸 S X × Views 𝔸} {m : Mem}

/-- A configuration of the RA pool that is stuck is stuck for the SC pool, erased. -/
theorem RPoolStuck9BA.erase (h : RPoolStuck9BA R.MR c m) : PoolStuck M c.1 (R.erase m) := by
  rcases h with h | ⟨i, k, v, κ, htr, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, k, v, κ, htr, (R.step_erase k v _ m hs).trans (congrArg some (Set.image_empty _))⟩

/-- A run of the RA pool that ends in a deadlock is one of the SC pool, erased. -/
theorem RPoolDeadlocks9BA.erase (h : RPoolDeadlocks9BA R.MR c m) : PoolDeadlocks M c.1 (R.erase m) := by
  obtain ⟨c', m', hr, hs⟩ := h
  exact ⟨c'.1, R.erase m', hr.erase R, hs.erase R⟩

/-- A run of the RA pool that ends in a deadlock is, erased, a run of the SC scheduler that is
blocked. -/
theorem RPoolDeadlocks9BA.blocked (h : RPoolDeadlocks9BA R.MR c m) :
    M.withSched.Blocked (run c.1) (R.erase m) :=
  blocked_of_poolDeadlocks R.sc_equivariant (h.erase R)

/-- **The total triple of the RA pool**: moreover no run diverges and none ends in a deadlock. -/
def Over.PoolTripleTotal9BA (σ : St 𝔸 S X) (P : Set W) (Q : Set (X × W)) : Prop :=
  R.PoolTriple σ P Q ∧ ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
    ¬ RPoolDiverges R.MR (σ, Views.init V) m ∧ ¬ RPoolDeadlocks9BA R.MR (σ, Views.init V) m

/-- The total triple of the RA pool with the frame kept: moreover no run diverges and none ends
in a deadlock. -/
def Over.PoolTripleTotalF9BA (σ : St 𝔸 S X) (P : Set W) (Q : Set (X × W)) : Prop :=
  R.PoolTripleF σ P Q ∧ ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
    ¬ RPoolDiverges R.MR (σ, Views.init V) m ∧ ¬ RPoolDeadlocks9BA R.MR (σ, Views.init V) m

variable {R} {σ : St 𝔸 S X} {P : Set W} {Q : Set (X × W)}

theorem Over.PoolTripleTotalF9BA.poolTripleTotal (ht : R.PoolTripleTotalF9BA σ P Q) :
    R.PoolTripleTotal9BA σ P Q :=
  ⟨ht.1.poolTriple, ht.2⟩

/-! ## The triple in the RA form -/

section Views

variable (R)

/-- The lift of a precondition: the views and the memories `(V, p)` with the erasure of `p` in
`P` and `V` current for `p`. -/
def Over.upPre (P : Set W) : Set (RA.View 𝔸 × Mem) := {y | R.erase y.2 ∈ P ∧ R.Cur y.1 y.2}

/-- The postcondition of the RA pool, for the postcondition `QR` of the main thread: the main
thread has a part of `QR` at its view, with a part of the memory.  `Machine.plus` on the RA
machine. -/
def plusR {Fml : Type} (QR : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)) :
    Set (X × RA.View 𝔸 × Mem) :=
  {y | ∃ pm τ, (y.1, y.2.1, ((pm, τ) : Part 𝔸 Mem Fml)) ∈ QR ∧ Sub pm y.2.2}

/-- **The triple of the RA pool on `σ`, in the RA form.**  The precondition is a set of views and
memories, and the postcondition a set of results, views and memories.  From a memory `p · g` and
a view `V` with `(V, p)` in `PR`, no run of the RA pool faults, and each exit, with the view `V'`
of the main thread at the exit, is an outcome `νB₁. (x₁, V₁, p' · g)` with `B₁` away from any
finite set given, `V ≤ V₁`, and `(x₁, V₁, p')` in `QR`.  The frame `g` is the same memory. -/
def Over.PoolTripleV (σ : St 𝔸 S X) (PR : Set (RA.View 𝔸 × Mem))
    (QR : Set (X × RA.View 𝔸 × Mem)) : Prop :=
  ∀ (V : RA.View 𝔸) (p g m : Mem), (V, p) ∈ PR → Join p g m →
    ¬ RPoolFaults R.MR (σ, Views.init V) m ∧
    ∀ B x V' m', RPoolExitsV R.MR (σ, Views.init V) m B x V' m' → ∀ F : Finset 𝔸,
      ∃ B₁ x₁ V₁ p' m₁, Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧
        Join p' g m₁ ∧ V ≤ V₁ ∧ (x₁, V₁, p') ∈ QR

/-- The total triple in the RA form: moreover no run diverges and none ends in a deadlock. -/
def Over.PoolTripleTotalV (σ : St 𝔸 S X) (PR : Set (RA.View 𝔸 × Mem))
    (QR : Set (X × RA.View 𝔸 × Mem)) : Prop :=
  R.PoolTripleV σ PR QR ∧ ∀ (V : RA.View 𝔸) (p g m : Mem), (V, p) ∈ PR → Join p g m →
    ¬ RPoolDiverges R.MR (σ, Views.init V) m ∧ ¬ RPoolDeadlocks9BA R.MR (σ, Views.init V) m

end Views

end RAV

end SSA
