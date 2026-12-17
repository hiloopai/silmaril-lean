module

public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolSyncRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiBindRuns.Thread.PoolLeRCongRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCongRuns.lean
   Revision 952b94c28e596adacb74fd2256af33d816556940. See docs/ssa/ssa-v2/comparisons/run-cong-bind.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- **The start.**  The pools of the one thread `c ; d` and of the one thread `c ; d'`, beside `E`, have the
reading of the pool of `c` beside the environment that goes on with `d`, which has no thread yet; and
the reading is valid, since `c` is valid on runs. -/
theorem SyncC.one (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : ValidRuns M sem Mid Sp D c p)
    (hsup : Supports (↑D : Set 𝔸) (Tree.bind c d))
    (hsup' : Supports (↑D : Set 𝔸) (Tree.bind c d'))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₀) (hK : Start E D₀ T t p o q)
    (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (hG : Sound M sem E (D₀, Cfg.one T t (Tree.bind c d) p o, q)) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml),
      SyncC M sem E d d' Mid Sp t D D₀ D₀ (Cfg.one T t (Tree.bind c d) p o)
        (Cfg.one T t (Tree.bind c d') p o) q (Cfg.one T t c p o)
        (Cfg.one T t (Tree.bind c d) p o) (Cfg.one T t (Tree.bind c d') p o) σ₂ g₁ :=
  SyncC.proof_one hW hM hE hI hsem hd hsd hc hsup hsup' hD hK hSp hF hG

/-- **Sequencing on the right, on runs, for a tree that is valid on runs: `c ; d ≤ c ; d'`**
(refinement.md 4.15, row 1).  Let `c` be valid on runs for `Mid`.  Let `d z ≤ d' z` on runs at each result `(z, r)`
of `Mid`, knowing the names known then, or more.  Then `c ; d ≤ c ; d'` on runs. -/
theorem LeR.bind_right_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : ValidRuns M sem Mid Sp D c p)
    (hle : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, r) ∈ Mid D' → LeR M sem Sp D' (d z) (d' z) r) :
    LeR M sem Sp D (Tree.bind c d) (Tree.bind c d') p :=
  LeR.proof_bind_right_runs hW hM hE hI hsem hd hd' hsd hc hle

/-- **`c ; [ret, d] ≤ c ; [ret, d']`, on runs, for a tree that is valid on runs.**  Let `c` be valid on runs for `Mid`.
Let `d z ≤ d' z` on runs at each result `(inr z, r)` of `Mid`, knowing the names known then, or more. -/
theorem LeR.bind_elim_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : ValidRuns M sem Mid Sp D c p)
    (hle : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (Sum.inr z, r) ∈ Mid D' → LeR M sem Sp D' (d z) (d' z) r) :
    LeR M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p :=
  LeR.proof_bind_elim_runs hW hM hE hI hsem hd hd' hsd hc hle

/-- **A node, on runs, for a node that is valid on runs.**  Let the node `a` alone be valid on runs for `Mid`.  Let
`κ r ≤ κ' r` on runs at each result of `Mid`, knowing the names known then, or more.  Then the node
followed by `κ` is below the node followed by `κ'`, on runs. -/
theorem LeR.node_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {a : (thrSigF 𝔸 Fml S).Act}
    {κ κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Mid : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hκ' : FunSupports (↑sd : Set 𝔸) κ') (hsd : sd ⊆ D)
    (ha : ValidRuns M sem Mid Sp D (Tree.op a) p)
    (hle : ∀ D' r p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (r, p') ∈ Mid D' → LeR M sem Sp D' (κ r) (κ' r) p') :
    LeR M sem Sp D (Tree.node a κ) (Tree.node a κ') p :=
  LeR.proof_node_runs hW hM hE hI hsem hκ hκ' hsd ha hle

end Pool

end SSA

namespace SSA.SC.Pool

namespace SyncC
export _root_.SSA.Pool.SyncC (one)
end SyncC

namespace LeR
export _root_.SSA.Pool.LeR (bind_right_runs bind_elim_runs node_runs)
end LeR

end SSA.SC.Pool
