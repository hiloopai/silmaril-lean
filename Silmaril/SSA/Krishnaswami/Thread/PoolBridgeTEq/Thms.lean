module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolBridgeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeTEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The first segment of (P7) (notes/concurrent/proofs-pools.md (P7), "A segment")

Two thread trees in one unfolding of `≈_T` (`TEqF` of `Thread/TEq.lean`), as pools of one thread
beside an environment with names, up to the end of the first segment:

* `TEqF.pool_in_seg`: while the thread of the first pool stays in its first segment, the second
  pool shows what the first shows: the states of the environment that a run comes to, those at
  which it diverges, and the infinite runs.
* `TEqF.pool_end`: where the thread of the first pool is at an end of its first segment, the second
  pool comes, renamed, to the same pool with its thread at a related end (`EndRel`): the same exit,
  or the same thread node with related continuations.

These are `shows_in_seg` and `end_rel` of `PoolBridgeCut.lean` at the clauses of `TEqF`.  They are the
part "A segment" of (P7).  The part "A tree with nodes" is not here: after a thread node the two
pools have related trees at each thread, and that such pools show the same is the rest of (P7).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : TEqRel 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml}
  {o : Option Fml}

open Pool in
/-- **(P7), in the first segment.**  While the thread of the pool of `c` stays in its first
segment, the pool of `c'` shows what the pool of `c` shows. -/
theorem TEqF.pool_in_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hF : M.TEqF sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    (∀ D₁ σ₁ q₁, (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁) →
        Covers M sem E D (Cfg.one T t c' p o) q q₁) ∧
      (∀ D₁ σ₁ q₁, (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁) →
        (segSys M sem E t).Div (D₁, σ₁, q₁) → DivAt M sem E D (Cfg.one T t c' p o) q q₁) ∧
      ((segSys M sem E t).Inf (D, Cfg.one T t c p o, q) →
        Infs M sem E D (Cfg.one T t c' p o) q) :=
  TEqF.proof_pool_in_seg hW hE hI hsem hF hD hS hfit

open Pool in
/-- **(P7), at the end of the first segment.**  Where the thread of the pool of `c` is at an end
`e` of its first segment, with the part `p₁`, the pool of `c'` comes, renamed, to the same pool with
its thread at an end related to `e` at the part.  The names that its run made and the run of `c`
did not are apart from any finite set `F`; the renaming fixes the names known at the start. -/
theorem TEqF.pool_end (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hF : M.TEqF sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml} {e : Tree.End 𝔸 Fml S X}
    (ht₁ : σ₁.pool.val t = some (c₁, p₁)) (he : Tree.cut c₁ = Tree.ret e) (F : Finset 𝔸) :
    ∃ (B B' N : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X) (c₁' : Tree (thrSigF 𝔸 Fml S).R X)
      (π : FinPerm 𝔸) (Dp : Finset 𝔸), D ∪ B ∪ N ⊆ D₁ ∧ Disjoint (B' \ B) F ∧
        EndRel sem R Q Sp (D ∪ N ∪ (B ∪ B')) e e' (p₁.1, p.2) ∧ Tree.cut c₁' = Tree.ret e' ∧
        Pool.Known E D₁ σ₁ q₁ ∧ Pool.Known E (D ∪ B' ∪ N) (σ₁.setThr t c₁' p₁) q₁ ∧
        (∀ a ∈ D, π a = a) ∧
        (sys M sem E).Reach (D, Cfg.one T t c' p o, q) (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) :=
  TEqF.proof_pool_end hW hE hI hsem hF hD hS hfit hr ht₁ he F

end Machine

end SSA
