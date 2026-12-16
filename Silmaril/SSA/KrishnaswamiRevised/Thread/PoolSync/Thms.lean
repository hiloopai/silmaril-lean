module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSync.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolSync

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSync.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

variable {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

namespace SyncRev

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' σ₁ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}

/-- **A step.**  If `t` has not returned, a step of `σ` is a step of `σ'`, and of `σ₀`. -/
theorem step (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ₁) (hd : Disjoint B D) :
    ∃ σ₀₁ σ₁', Step M sem σ' g s B N σ₁' ∧ SyncRev M sem d d' t Qt (D ∪ N) σ₀₁ σ₁ σ₁' g :=
  proof_step hQt hS hnt h hd

/-- **A move.**  A move of the environment beside `σ` is the move beside `σ'`, and a move beside
`σ₀`. -/
theorem move (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g)
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ₁ g') (hfit : Fits sem σ₁ g') :
    ∃ σ₀₁ σ₁', Move sem σ' g l σ₁' g' ∧ SyncRev M sem d d' t Qt D σ₀₁ σ₁ σ₁' g' ∧
      σ₀₁.pool = σ₀.pool :=
  proof_move hQt hS h hfit

/-- If `t` has not returned, a thread of `σ` at `⊥` is at `⊥` in `σ'`. -/
theorem atBot (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) (hb : σ.AtBot) : σ'.AtBot :=
  proof_atBot hS hnt hb

/-- Two pools with no thread are the same. -/
theorem eq_of_empty (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g) (he : σ.pool.dom = ∅) : σ' = σ :=
  proof_eq_of_empty hS he

end SyncRev

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- The two pools take the same steps, beside the same moves, until `t` returns on the right. -/
theorem sync_untilRev (hW : NomSepAlg.W1 𝔸 W) (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) :
    (sys M sem E).Until (sys M sem E) (SyncStRev M sem E d d' t Qt Sp False)
      (SyncStRev M sem E d d' t Qt Sp True) :=
  proof_sync_untilRev hW hQt

/-- A thread that returns on the left only: the tree, with its results on the left. -/
theorem safeD_inlRev {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (h : M.SafeDRev sem (fun _ => Set.univ) Sp D c p) (t s : 𝔸) :
    M.SafeDRev sem (syncPost (Y := Y) (Z := Z) t (fun _ => ∅) s) Sp D
      (Tree.bind c fun y => Tree.ret (Sum.inl y)) p :=
  proof_safeD_inlRev h t s

/-- **Two pools that go on with two continuations are in the order, if no thread returns.** -/
theorem SyncRev.poolLe_none (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)}
    {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncRev M sem d d' t (fun _ => ∅) D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (htD : t ∈ D) : PoolLe M sem E D σ σ' q :=
  SyncRev.proof_poolLe_none hW hS hK htD

/-- **The thread `t` has returned.**  The pool `σ` is below the pool with `t` at `d' z`, by (P3), and this
pool goes on with `d'` as `σ'` does, with no thread that returns.  The trees `d z` and `d' z` may stop the
thread with a part of `Sp`, if `t` may by its run token. -/
theorem SyncRev.switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeSRev M sem Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) : PoolLe M sem E D σ σ' q :=
  SyncRev.proof_switch hW hM hE hI hsem hle hS hK hSp ht

/-- **Two pools that go on with two continuations are in the order.**  The pool `σ` is `σ₀` followed by
`d`, and `σ'` is `σ₀` followed by `d'`.  The thread `t` of `σ₀` returns `z` with a part of `Qt`, where `d z ≤ d' z`; no
other thread returns.  The trees `d z` and `d' z` may stop the thread with a part of `Sp`, if `t` may by
its run token.  Then what `σ` shows beside an environment with names, from a state whose names are
known, `σ'` shows. -/
theorem SyncRev.poolLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeSRev M sem Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q) (htD : t ∈ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ σ' q :=
  SyncRev.proof_poolLe hW hM hE hI hsem hQt hle hS hK htD hSp

end Pool

end SSA
