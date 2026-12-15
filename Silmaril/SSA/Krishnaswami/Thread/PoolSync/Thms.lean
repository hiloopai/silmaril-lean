module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSync.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolSync

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSync.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The ids of a pool -/

section Ids

variable {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The ids of the pool after a step are those before, and the id that the thread has learnt. -/
theorem Step.ids {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ N :=
  Step.proof_ids h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move of the environment makes no id of the pool, and keeps its threads. -/
theorem Move.ids {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : σ'.pool = σ.pool ∧ σ'.out.dom ⊆ σ.out.dom :=
  Move.proof_ids h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The threads of the pool after a step are those before, and the thread that the step makes. -/
theorem Step.pool_dom {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') : σ'.pool.dom ⊆ σ.pool.dom ∪ B :=
  Step.proof_pool_dom h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step keeps the run token of a thread of the pool after, but of the one that it makes. -/
theorem Step.tok_of {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {t : 𝔸} (ht : t ∉ B) (htp : t ∈ σ'.pool.dom) :
    σ'.tok.val t = σ.tok.val t :=
  Step.proof_tok_of h ht htp

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move keeps the run token of a thread of the pool: the token that it takes is of a result. -/
theorem Move.tok_of {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hd : Disjoint σ.pool.dom σ.out.dom) {t : 𝔸}
    (ht : t ∈ σ.pool.dom) : σ'.tok.val t = σ.tok.val t :=
  Move.proof_tok_of h hd ht

variable {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}

/-- A good pool is good knowing more, if the postconditions grow with the names known. -/
theorem GoodQ.mono (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (h : GoodQ M sem Qr D σ g)
    (hD : D ⊆ D') : GoodQ M sem Qr D' σ g :=
  GoodQ.proof_mono hmono h hD

/-- A pool that is good for some results is good for any result. -/
theorem GoodQ.good (h : GoodQ M sem Qr D σ g) : Good M sem D σ g :=
  ⟨h.fits, fun t c p ht => (h.safe t c p ht).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)⟩

end Ids

variable {Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A tree that is not `⊥` and not a result on the right has the root of the tree that goes on. -/
theorem head_bnd (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
    (ha : a ≠ ⊥) (hr : ∀ z, a ≠ Tree.ret (Sum.inr z)) :
    Head (Bnd d) InlRel a (Tree.bind a (Sum.elim Tree.ret d)) :=
  proof_head_bnd d ha hr

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A label of a move is the label that it is on the left. -/
theorem lrel_inl {l l' : MvLbl 𝔸 W Fml Y} {l₀ : MvLbl 𝔸 W Fml (Y ⊕ Z)}
    (h : LRel (fun y z => InlRel z y) l l₀) (h' : LRel InlRel l₀ l') : l' = l :=
  proof_lrel_inl h h'

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem syncPost_mono {t : 𝔸} {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (s : 𝔸) (D₁ D₂ : Finset 𝔸) (hD : D₁ ⊆ D₂) :
    (syncPost t Qt s D₁ : Set ((Y ⊕ Z) × Part 𝔸 W Fml)) ⊆ syncPost t Qt s D₂ :=
  proof_syncPost_mono hQt s D₁ D₂ hD

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

namespace Sync

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' σ₁ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}

/-- A thread that has returned on the right is `t`, with a part of `Qt`. -/
theorem no_inr (hS : Sync M sem d d' t Qt D σ₀ σ σ' g) {s : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    (hs : σ₀.pool.val s = some (Tree.ret (Sum.inr z), p)) : s = t ∧ (z, p) ∈ Qt D :=
  proof_no_inr hS hs

theorem mono (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    (hD : D ⊆ D') : Sync M sem d d' t Qt D' σ₀ σ σ' g :=
  proof_mono hQt hS hD

/-- A thread other than `t`, or `t` if it has not returned, is not at a result on the right. -/
theorem ne_inr (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {p : Part 𝔸 W Fml} (hs : σ₀.pool.val s = some (a, p))
    (z : Z) : a ≠ Tree.ret (Sum.inr z) :=
  proof_ne_inr hS hnt hs z

/-- **A step.**  If `t` has not returned, a step of `σ` is a step of `σ'`, and of `σ₀`. -/
theorem step (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ₁) (hd : Disjoint B D) :
    ∃ σ₀₁ σ₁', Step M sem σ' g s B N σ₁' ∧ Sync M sem d d' t Qt (D ∪ N) σ₀₁ σ₁ σ₁' g :=
  proof_step hQt hS hnt h hd

/-- **A move.**  A move of the environment beside `σ` is the move beside `σ'`, and a move beside
`σ₀`. -/
theorem move (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ₁ g') (hfit : Fits sem σ₁ g') :
    ∃ σ₀₁ σ₁', Move sem σ' g l σ₁' g' ∧ Sync M sem d d' t Qt D σ₀₁ σ₁ σ₁' g' ∧
      σ₀₁.pool = σ₀.pool :=
  proof_move hQt hS h hfit

/-- If `t` has not returned, a thread of `σ` at `⊥` is at `⊥` in `σ'`. -/
theorem atBot (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) (hb : σ.AtBot) : σ'.AtBot :=
  proof_atBot hS hnt hb

/-- Two pools with no thread are the same. -/
theorem eq_of_empty (hS : Sync M sem d d' t Qt D σ₀ σ σ' g) (he : σ.pool.dom = ∅) : σ' = σ :=
  proof_eq_of_empty hS he

end Sync

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- The two pools take the same steps, beside the same moves, until `t` returns on the right. -/
theorem sync_until (hW : NomSepAlg.W1 𝔸 W) (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) :
    (sys M sem E).Until (sys M sem E) (SyncSt M sem E d d' t Qt Sp False)
      (SyncSt M sem E d d' t Qt Sp True) :=
  proof_sync_until hW hQt

/-- A thread that returns on the left only: the tree, with its results on the left. -/
theorem safeD_inl {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (h : M.SafeD sem (fun _ => Set.univ) Sp D c p) (t s : 𝔸) :
    M.SafeD sem (syncPost (Y := Y) (Z := Z) t (fun _ => ∅) s) Sp D
      (Tree.bind c fun y => Tree.ret (Sum.inl y)) p :=
  proof_safeD_inl h t s

/-- **Two pools that go on with two continuations are in the order, if no thread returns.** -/
theorem Sync.poolLe_none (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)}
    {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : Sync M sem d d' t (fun _ => ∅) D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (htD : t ∈ D) : PoolLe M sem E D σ σ' q :=
  Sync.proof_poolLe_none hW hS hK htD

/-- **The thread `t` has returned.**  The pool `σ` is below the pool with `t` at `d' z`, by (P3), and this
pool goes on with `d'` as `σ'` does, with no thread that returns.  The trees `d z` and `d' z` may stop the
thread with a part of `Sp`, if `t` may by its run token. -/
theorem Sync.switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeS M sem Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : Sync M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) : PoolLe M sem E D σ σ' q :=
  Sync.proof_switch hW hM hE hI hsem hle hS hK hSp ht

/-- **Two pools that go on with two continuations are in the order.**  The pool `σ` is `σ₀` followed by
`d`, and `σ'` is `σ₀` followed by `d'`.  The thread `t` of `σ₀` returns `z` with a part of `Qt`, where `d z ≤ d' z`; no
other thread returns.  The trees `d z` and `d' z` may stop the thread with a part of `Sp`, if `t` may by
its run token.  Then what `σ` shows beside an environment with names, from a state whose names are
known, `σ'` shows. -/
theorem Sync.poolLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeS M sem Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : Sync M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q) (htD : t ∈ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ σ' q :=
  Sync.proof_poolLe hW hM hE hI hsem hQt hle hS hK htD hSp

end Pool

end SSA
