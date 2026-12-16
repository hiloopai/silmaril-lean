module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSafe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
  {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

namespace GoodQRev

/-- A pool in which one thread has taken a step is good, if the thread is safe with its new
part. -/
theorem of_setThr (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQRev M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} {D₁ : Finset 𝔸}
    (hpool : τ.pool = σ.pool) (hD : D ⊆ D') (hD₁ : D₁ ⊆ D') (hfit : Fits sem (τ.setThr t c' p') g)
    (htok : ∀ s Q, σ.tok.val s = some Q → τ.tok.val s = some Q)
    (hs : M.SafeDRev sem (Qr t) (σ.stopPost sem t) D₁ c' p') :
    GoodQRev M sem Qr D' (τ.setThr t c' p') g :=
  proof_of_setThr hmono hG hpool hD hD₁ hfit htok hs

/-- A pool that a thread has left is good. -/
theorem of_dropThr (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQRev M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (hpool : τ.pool = σ.pool.erase t) (hD : D ⊆ D') (hfit : Fits sem τ g)
    (htok : ∀ s Q, s ≠ t → σ.tok.val s = some Q → τ.tok.val s = some Q) :
    GoodQRev M sem Qr D' τ g :=
  proof_of_dropThr hmono hG hpool hD hfit htok

/-- **Lemma 0, no fault.**  No thread of a good pool faults. -/
theorem not_fault (hG : GoodQRev M sem Qr D σ g) : ¬ Fault M sem σ g :=
  proof_not_fault hG

/-- **Lemma 0, a step.**  A step of a good pool, whose new names avoid the names known, gives a
good pool, which knows the names that the thread has learnt. -/
theorem step {t : 𝔸} {B N : Finset 𝔸} (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hG : GoodQRev M sem Qr D σ g) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) : GoodQRev M sem Qr (D ∪ N) σ' g :=
  proof_step hmono hG h hd

/-- **Lemma 0, a move.**  A move of the environment after which the pool fits keeps it good. -/
theorem move {l : MvLbl 𝔸 W Fml X} (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hG : GoodQRev M sem Qr D σ g) (h : Move sem σ g l σ' g')
    (hfit : Fits sem σ' g') : GoodQRev M sem Qr D σ' g' :=
  proof_move hmono hG h hfit

/-- **Lemma 0.**  A run of a good pool ends at a good pool. -/
theorem run {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)}
    (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hr : Run M sem D σ g e D' σ' g') : GoodQRev M sem Qr D σ g → GoodQRev M sem Qr D' σ' g' :=
  proof_run hmono hr

end GoodQRev

namespace GoodRev

/-- **Lemma 0, a step.**  A step of a good pool, whose new names avoid the names known, gives a
good pool, which knows the names that the thread has learnt. -/
theorem step {t : 𝔸} {B N : Finset 𝔸} (hG : GoodRev M sem D σ g) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) : GoodRev M sem (D ∪ N) σ' g :=
  GoodQRev.step (fun _ _ _ _ => Set.Subset.rfl) hG h hd

/-- **Lemma 0, a move.**  A move of the environment after which the pool fits keeps it good. -/
theorem move {l : MvLbl 𝔸 W Fml X} (hG : GoodRev M sem D σ g) (h : Move sem σ g l σ' g')
    (hfit : Fits sem σ' g') : GoodRev M sem D σ' g' :=
  GoodQRev.move (fun _ _ _ _ => Set.Subset.rfl) hG h hfit

/-- **Lemma 0.**  A run of a good pool ends at a good pool. -/
theorem run {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)}
    (hr : Run M sem D σ g e D' σ' g') (hG : GoodRev M sem D σ g) : GoodRev M sem D' σ' g' :=
  GoodQRev.run (fun _ _ _ _ => Set.Subset.rfl) hr hG

/-- **Lemma 0.**  A good pool is safe: no run of it, along any trace, has a fault. -/
theorem run_not_fault {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)} (hG : GoodRev M sem D σ g)
    (hr : Run M sem D σ g e D' σ' g') : ¬ Fault M sem σ' g' :=
  GoodQRev.not_fault (GoodRev.run hr hG)

end GoodRev

end Pool

end SSA
