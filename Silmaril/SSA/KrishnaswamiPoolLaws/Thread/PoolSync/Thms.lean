module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolSync

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSync.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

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

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A tree that returns on the left only is not a result on the right. -/
theorem IsInl.ne_inr {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} (h : IsInl a) (z : Z) :
    a ≠ Tree.ret (Sum.inr z) :=
  IsInl.proof_ne_inr h z

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A tree that returns on the left only, read twice: a result, or a node whose subtrees return
on the left only. -/
theorem IsInl.head {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} (h : IsInl a) (ha : a ≠ ⊥) :
    Head (fun c c' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z) => c' = c ∧ IsInl c) Eq a a :=
  IsInl.proof_head h ha

section GoodM

variable {Qr : 𝔸 → Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ σ₀₁ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {g g' : Part 𝔸 W Fml}

theorem GoodQRev.goodM (h : GoodQRev M sem Qr D σ₀ g) : GoodM M sem Qr D σ₀ g :=
  ⟨h.fits, fun s a p hs => Or.inr (h.safe s a p hs)⟩

theorem GoodM.mono (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (h : GoodM M sem Qr D σ₀ g)
    (hD : D ⊆ D') : GoodM M sem Qr D' σ₀ g :=
  GoodM.proof_mono hmono h hD

/-- **A step.**  The thread that steps is taken alone, beside the others (`Step.split_left`).  If it
is safe, it and its child are safe after (`GoodQRev.step`).  If it returns on the left only, so do
it and its child after (`Step.rel`).  The other threads are as they were. -/
theorem GoodM.step {s : 𝔸} {B N : Finset 𝔸}
    (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodM M sem Qr D σ₀ g)
    (h : Step M sem σ₀ g s B N σ₀₁) (hd : Disjoint B D) : GoodM M sem Qr (D ∪ N) σ₀₁ g :=
  GoodM.proof_step hmono hG h hd

/-- **A move.**  A move of the environment after which the pool fits keeps it. -/
theorem GoodM.move {l : MvLbl 𝔸 W Fml (Y ⊕ Z)}
    (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodM M sem Qr D σ₀ g)
    (h : Move sem σ₀ g l σ₀₁ g') (hfit : Fits sem σ₀₁ g') : GoodM M sem Qr D σ₀₁ g' :=
  GoodM.proof_move hmono hG h hfit

end GoodM

theorem SyncRev.syncM {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
    {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml}
    (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g) : SyncM M sem d d' t Qt D σ₀ σ σ' g :=
  ⟨hS.shadow.goodM, hS.left, hS.right⟩

namespace SyncM

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' σ₁ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}

/-- A thread that has returned on the right is `t`, with a part of `Qt`. -/
theorem no_inr (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g) {s : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    (hs : σ₀.pool.val s = some (Tree.ret (Sum.inr z), p)) : s = t ∧ (z, p) ∈ Qt D :=
  proof_no_inr hS hs

theorem mono (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    (hD : D ⊆ D') : SyncM M sem d d' t Qt D' σ₀ σ σ' g :=
  proof_mono hQt hS hD

/-- A thread other than `t`, or `t` if it has not returned, is not at a result on the right. -/
theorem ne_inr (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {p : Part 𝔸 W Fml} (hs : σ₀.pool.val s = some (a, p))
    (z : Z) : a ≠ Tree.ret (Sum.inr z) :=
  proof_ne_inr hS hnt hs z

/-- **A step.**  If `t` has not returned, a step of `σ` is a step of `σ'`, and of `σ₀`. -/
theorem step (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ₁) (hd : Disjoint B D) :
    ∃ σ₀₁ σ₁', Step M sem σ' g s B N σ₁' ∧ SyncM M sem d d' t Qt (D ∪ N) σ₀₁ σ₁ σ₁' g :=
  proof_step hQt hS hnt h hd

/-- **A move.**  A move of the environment beside `σ` is the move beside `σ'`, and a move beside
`σ₀`. -/
theorem move (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ₁ g') (hfit : Fits sem σ₁ g') :
    ∃ σ₀₁ σ₁', Move sem σ' g l σ₁' g' ∧ SyncM M sem d d' t Qt D σ₀₁ σ₁ σ₁' g' ∧
      σ₀₁.pool = σ₀.pool :=
  proof_move hQt hS h hfit

/-- If `t` has not returned, a thread of `σ` at `⊥` is at `⊥` in `σ'`. -/
theorem atBot (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) (hb : σ.AtBot) : σ'.AtBot :=
  proof_atBot hS hnt hb

/-- Two pools with no thread are the same. -/
theorem eq_of_empty (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g) (he : σ.pool.dom = ∅) : σ' = σ :=
  proof_eq_of_empty hS he

end SyncM

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}

/-- The two pools take the same steps, beside the same moves, until `t` returns on the right. -/
theorem sync_untilM (hW : NomSepAlg.W1 𝔸 W) (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hJ : ∀ u u', J u → (sys M sem E).tr u u' → J u') :
    (sys M sem E).Until (sys M sem E) (SyncStM M sem E d d' t Qt Sp J False)
      (SyncStM M sem E d d' t Qt Sp J True) :=
  proof_sync_untilM hW hQt hJ

/-- **Two pools that go on with two continuations are in the order, if no thread returns.** -/
theorem SyncM.poolLe_none (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)}
    {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncM M sem d d' t (fun _ => ∅) D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (htD : t ∈ D) : PoolLe M sem E D σ σ' q :=
  SyncM.proof_poolLe_none hW hS hK htD

/-- **The thread `t` has returned.**  The pool `σ` is below the pool with `t` at `d' z`, by (P3), and this
pool goes on with `d'` as `σ'` does, with no thread that returns.  The tree `d' z` shows what `d z` shows,
for a thread that may stop with a part of `Sp`, and no run of `σ` comes to a fault.  Nothing is asked
of the pool with `d' z`, and no safety of `d' z`: in the pool before the continuations the thread `t` is
then at `d' z` with its results on the left, which returns on the left only (`GoodM`). -/
theorem SyncM.switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D →
      ShowsLeS M sem Sp D (d z) (d' z) p ∧ Supports (↑D : Set 𝔸) (d' z))
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hG : Sound M sem E (D, σ, q))
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) : PoolLe M sem E D σ σ' q :=
  SyncM.proof_switch hW hM hE hI hsem hle hS hK hG hSp ht

/-- **Two pools that go on with two continuations are in the order, with the invariant.**  The pool `σ`
is `σ₀` followed by `d`, and `σ'` is `σ₀` followed by `d'`.  The thread `t` of `σ₀` returns `z` with a part of `Qt`,
where `d' z` shows what `d z` shows; no other thread returns.  No run of `σ` beside `E` comes to a fault
(`Sound`).  Then what `σ` shows beside `E`, an environment with names, from a state whose names are
known, `σ'` shows.  No safety of `d z` and of `d' z` is asked, and nothing of `σ'`. -/
theorem SyncM.poolLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D →
      ShowsLeS M sem Sp D (d z) (d' z) p ∧ Supports (↑D : Set 𝔸) (d' z))
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q) (htD : t ∈ D)
    (hG : Sound M sem E (D, σ, q))
    (hSp : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ σ' q :=
  SyncM.proof_poolLe hW hM hE hI hsem hQt hle hS hK htD hG hSp

/-- **Two pools that go on with two continuations are in the order.**  The pool `σ` is `σ₀` followed by
`d`, and `σ'` is `σ₀` followed by `d'`.  The thread `t` of `σ₀` returns `z` with a part of `Qt`, where `d z ≤ d' z`; no
other thread returns.  The trees `d z` and `d' z` may stop the thread with a part of `Sp`, if `t` may by
its run token.  Then what `σ` shows beside an environment with names, from a state whose names are
known, `σ'` shows. -/
theorem SyncRev.poolLe_via_syncM (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeSRev M sem Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q) (htD : t ∈ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ σ' q :=
  hS.syncM.poolLe hW hM hE hI hsem hQt
    (fun D z p h => ⟨(hle D z p h).shows, (hle D z p h).safe'.supports⟩) hK htD
    (GoodRev.sound (u := (D, σ, q)) hS.good) hSp

end Pool

end SSA
