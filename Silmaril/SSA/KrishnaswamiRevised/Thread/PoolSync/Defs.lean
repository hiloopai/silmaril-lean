module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUntil.Thms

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

/-! ## The ids of a pool -/

section Ids

variable {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}

/-- A good pool is good knowing more, if the postconditions grow with the names known. -/
theorem GoodQRev.mono (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (h : GoodQRev M sem Qr D σ g)
    (hD : D ⊆ D') : GoodQRev M sem Qr D' σ g :=
  ⟨h.fits, fun t c p ht => (h.safe t c p ht).weaken hD (hmono t) (fun _ _ _ _ hq => hq)⟩

/-- A pool that is good for some results is good for any result. -/
theorem GoodQRev.good (h : GoodQRev M sem Qr D σ g) : GoodRev M sem D σ g :=
  ⟨h.fits, fun t c p ht => (h.safe t c p ht).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)⟩

end Ids

/-! ## A tree that goes on with a continuation -/

variable {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## Two pools that go on with two continuations -/

/-- The pool `σ` is `σ₀`, whose threads go on with `d`, and `σ'` is `σ₀`, whose threads go on with `d'`.  The pool
`σ₀` is good: its thread `t` returns on the right in `Qt`, and no other thread returns on the right.
The pool `σ` is good. -/
structure SyncRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸) (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml))
    (D : Finset 𝔸) (σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)) (σ σ' : Cfg 𝔸 S W Fml Y) (g : Part 𝔸 W Fml) :
    Prop where
  /-- the pool before the continuations is good -/
  shadow : GoodQRev M sem (syncPost t Qt) D σ₀ g
  /-- the first pool goes on with `d` -/
  left : PRel (Bnd d) InlRel σ₀ σ
  /-- the second pool goes on with `d'` -/
  right : PRel (Bnd d') InlRel σ₀ σ'
  /-- the first pool is good -/
  good : GoodRev M sem D σ g

namespace SyncRev

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' σ₁ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}

/-- A thread that has returned on the right is `t`, with a part of `Qt`. -/
theorem no_inr (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g) {s : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    (hs : σ₀.pool.val s = some (Tree.ret (Sum.inr z), p)) : s = t ∧ (z, p) ∈ Qt D :=
  (hS.shadow.safe s _ p hs).unfold.ret (Sum.inr z) rfl z rfl

theorem mono (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g)
    (hD : D ⊆ D') : SyncRev M sem d d' t Qt D' σ₀ σ σ' g :=
  ⟨hS.shadow.mono (syncPost_mono hQt) hD, hS.left, hS.right, GoodRev.mono hS.good hD⟩

/-- A thread other than `t`, or `t` if it has not returned, is not at a result on the right. -/
theorem ne_inr (hS : SyncRev M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {p : Part 𝔸 W Fml} (hs : σ₀.pool.val s = some (a, p))
    (z : Z) : a ≠ Tree.ret (Sum.inr z) := by
  rintro rfl
  obtain ⟨rfl, -⟩ := hS.no_inr hs
  exact hnt z p hs

end SyncRev

/-! ## The two pools beside an environment -/

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

/-- Two states of the two pools beside `E`: they know the same names, with the same state of `E`, and
the names of the first are known.  The id `t` is known, and while `t` is a thread it may stop with
a part of `Sp`, by its run token.  The flag says whether the thread `t` has returned on the right. -/
inductive SyncStRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸)
    (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (b : Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop
  | mk {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} :
      SyncRev M sem d d' t Qt D σ₀ σ σ' (E.part q) → Known E D σ q → t ∈ D →
      (t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t)) →
      (b ↔ ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) →
      SyncStRev M sem E d d' t Qt Sp b (D, σ, q) (D, σ', q)

end Pool

end SSA
