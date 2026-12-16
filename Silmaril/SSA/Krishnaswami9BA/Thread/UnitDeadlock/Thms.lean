module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitDeadlock.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.UnitDeadlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitDeadlock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

section Shape

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- `AtForkJoin`, at names that are equal to `ℓ` and to the id of the child. -/
theorem AtForkJoin.intro {ℓ : 𝔸} {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hc : ∃ (ℓ' : 𝔸)
      (κc : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ'⟩ → Tree (thrSigF 𝔸 Fml S).R X),
      ℓ' = ℓ ∧ κ (Sum.inr PUnit.unit) = Tree.node ⟨.inr .acquire, ℓ'⟩ κc)
    (hj : ∀ a : 𝔸, ∃ (a' : 𝔸)
      (κj : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a'⟩ → Tree (thrSigF 𝔸 Fml S).R X),
      a' = a ∧ κ (Sum.inl a) = Tree.node ⟨.inr .join, a'⟩ κj) :
    AtForkJoin 𝔸 S Fml X ℓ (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) :=
  AtForkJoin.proof_intro hc hj

end Shape

/-! ## The runs -/

section Runs

variable {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t s : 𝔸} {B N : Finset 𝔸} {n : ℕ}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- At each stage the main thread is in the pool. -/
theorem Stage.mem (h : Stage t n σ) : t ∈ σ.pool.dom :=
  Stage.proof_mem h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- At each stage no thread is at `⊥`. -/
theorem Stage.not_bot (h : Stage t n σ) : ¬ σ.AtBot :=
  Stage.proof_not_bot h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step takes a stage to the next**; from the stage `3` there is none: the child waits for the
lock, which the table has held, and the parent for the child, which the table has running. -/
theorem Stage.step (h : Stage t n σ) (hst : Step M sem σ g s B N σ') : Stage t (n + 1) σ' :=
  Stage.proof_step h hst

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Beside the environment that does not move, a run from a stage comes to a stage. -/
theorem Stage.reach {x x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X g).Q}
    (hr : (sys M sem (Env.still X g)).Reach x x') (h : ∃ n, Stage t n x.2.1) :
    ∃ n, Stage t n x'.2.1 :=
  Stage.proof_reach hr h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Beside the environment that does not move, no state at a stage diverges: after at most three
steps no thread has a step, and no thread is at `⊥`. -/
theorem Stage.not_div : ∀ (k n : ℕ), n + k = 4 →
    ∀ x : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X g).Q, Stage t n x.2.1 →
      ¬ (sys M sem (Env.still X g)).Div x :=
  Stage.proof_not_div k n

end Runs

/-! ## (N3) -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- **(N3).**  A unit of the shape `Deadlock`, with a part that has no token, does not have `nb`:
beside the environment that does not move, with the empty table, the run with no step covers the
state of the environment, and no run ends or diverges. -/
theorem not_nbU_of_deadlock {h : W} (hc : Deadlock 𝔸 S Fml X c) (hSp : StopOk sem Sp none) :
    ¬ NbU M sem Sp D c ((h, emp) : Part 𝔸 W Fml) :=
  proof_not_nbU_of_deadlock hc hSp

/-- **(N3), `ro`.**  A unit of the shape `Deadlock` does not have `ro`: a unit with `ro` has
`nb`. -/
theorem not_roU_of_deadlock {h : W} (hc : Deadlock 𝔸 S Fml X c) (hSp : StopOk sem Sp none) :
    ¬ RoU M sem Sp D c ((h, emp) : Part 𝔸 W Fml) := fun hr =>
  not_nbU_of_deadlock hc hSp hr.nbU

end Pool

end SSA
