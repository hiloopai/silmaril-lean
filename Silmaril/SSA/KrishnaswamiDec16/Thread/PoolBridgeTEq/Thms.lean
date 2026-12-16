module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolBridgeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeTEq.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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
/-- **(P7), a divergence in the first segment.**  Where the pool of `c` diverges with its thread in
its first segment, the pool of `c'` comes to the state of the environment renamed and diverges
there, with its thread in its first segment.  The renaming fixes the names known at the start. -/
theorem TEqFRev.pool_div_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hF : M.TEqFRev sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁))
    (hd : (segSys M sem E t).Div (D₁, σ₁, q₁)) :
    ∃ (π : FinPerm 𝔸) (Dp : Finset 𝔸) (σ₁' : Cfg 𝔸 S W Fml X), (∀ a ∈ D, π a = a) ∧
      (segSys M sem E t).Reach (D, Cfg.one T t c' p o, q) (Dp, σ₁', π • q₁) ∧
        (segSys M sem E t).Div (Dp, σ₁', π • q₁) :=
  TEqFRev.proof_pool_div_seg hW hE hI hsem hF hD hS hfit hr hd

open Pool in
/-- **(P7), the infinite runs in the first segment.** -/
theorem TEqFRev.pool_inf_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hF : M.TEqFRev sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    (hi : (segSys M sem E t).Inf (D, Cfg.one T t c p o, q)) :
    (segSys M sem E t).Inf (D, Cfg.one T t c' p o, q) :=
  TEqFRev.proof_pool_inf_seg hW hE hI hsem hF hD hS hfit hi

open Pool in
/-- **(P7), at the end of the first segment.**  Where the thread of the pool of `c` is at an end
`e` of its first segment, with the part `p₁`, the pool of `c'` comes, renamed, to the same pool with
its thread at an end related to `e` at the part.  The names that its run made and the run of `c`
did not are apart from any finite set `F`; the renaming fixes the names known at the start.  In
the run of `c'` the thread stays in its first segment. -/
theorem TEqFRev.pool_end_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hF : M.TEqFRev sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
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
        (segSys M sem E t).Reach (D, Cfg.one T t c' p o, q)
          (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) :=
  TEqFRev.proof_pool_end_seg hW hE hI hsem hF hD hS hfit hr ht₁ he F

end Machine

end SSA
