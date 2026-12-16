module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeUnfold.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolBridgeUnfold

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeUnfold.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
/-- **From the end of the first segment.**  Let `c` and `c'` be in one unfolding of `≈_T` over a
relation `R` that is inside `≤`.  Where the thread of the pool of `c` is at an end of its first
segment, the pool of `c'` shows, from its start, what the pool of `c` shows from there, renamed by a
permutation that fixes the names known at the start. -/
theorem TEqFRev.at_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeSRev M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) :
    RunLe M sem E D u₁ (D, Cfg.one T t c' p o, q) :=
  TEqFRev.proof_at_end hW hM hE hI hsem hR hSpm hF hD hS hSp hfit hr he

open Pool in
/-- **`≤` is closed under one unfolding of `≈_T`.**  Let `c` and `c'` be in one unfolding of `≈_T`
over a relation `R`, and let trees in `R` be in `≤`.  Then `c ≤ c'`. -/
theorem TEqFRev.le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeSRev M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) : LeSRev M sem Sp D₀ c c' p :=
  TEqFRev.proof_le hW hM hE hI hsem hR hSpm hF

end Machine

end SSA
