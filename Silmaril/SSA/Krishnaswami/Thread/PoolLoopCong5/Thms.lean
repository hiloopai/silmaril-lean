module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLoopCong5

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong5.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The congruence of `≤` for loops: the infinite traces ((P4), loops)

With the hypotheses of the congruence (`LoopHyp`), if the pool of the one thread `c† a` has a run
with infinitely many marked moves beside an environment with names, so has the pool of `c'† a`
(`infs_dagger`).

The proof goes by stages (`bdry_inf_stage`), from a pool whose thread is about to start a round
(`BdryAt`) to the next, with a marked move between them.  In a stage, the run of the pool of the loop
of `c` up to its first marked move is a run of the first pool with `n` rounds of `c` for the thread,
beside the gate, which takes no result on the right before a marked move (`BdryAt.prefix`); after the
marked move the run goes on beside the gate, which is open.  The `n` rounds of `c` are below `n` rounds
of `c'` (`BdryAt.poolLe`), so the first pool with `n` rounds of `c'` has an infinite run beside the gate.
That run is a run beside the environment that goes on with the loop of `c'`, or it comes to a state
with a result on the right in the outbox, which the gate lets through: after a marked move
(`gate_agree`).  There the thread is about to start a round again (`BdryAt.next`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}

/-- **A stage, for the infinite traces.**  Where the thread is about to start a round and the pool of
the loop of `c` has an infinite run, the pool of the loop of `c'` has one, or it has a run with a marked
move to a pool where the thread is about to start a round again, and the pool of the loop of `c` has
an infinite run. -/
theorem bdry_inf_stage (H : LoopHyp M sem J sd c c')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
    {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hi : (sys M sem E).Inf (D, σc, qc)) :
    (sys M sem E).Inf u' ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A)
        (r₂ : Part 𝔸 W Fml) (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdryAt M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
          (sys M sem E).Inf (D₂, σc₂, qc₂) :=
  proof_bdry_inf_stage H hB hi

/-- **(P4), loops, the infinite traces.**  With the hypotheses of the congruence, if the pool of the
one thread `c† a`, at a part of the invariant, has a run with infinitely many marked moves beside an
environment with names, so has the pool of `c'† a`. -/
theorem infs_dagger (H : LoopHyp M sem J sd c c') {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q :=
  proof_infs_dagger H hsd ha hm hK hF hi

end Pool

end SSA
