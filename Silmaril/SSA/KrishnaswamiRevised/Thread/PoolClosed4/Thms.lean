module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed4.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed3.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolClosed4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed4.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-! ## What a step does to `RelRev` -/

namespace RelRev

/-- A pool that is related to a configuration of the scheduler is good, for no result of a
child. -/
theorem good (hR : RelRev M sem t₀ g D σs w σ) : GoodQRev M sem (mainPost t₀) D σ g :=
  proof_good hR

/-- The whole of the pool is the state of the model. -/
theorem whole_eq (hR : RelRev M sem t₀ g D σs w σ) {z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) :=
  proof_whole_eq hR hF

/-- The pool after a step is related to a configuration of the scheduler, if the two have the same
threads, trees and table, and the whole is the state of the model. -/
theorem of_step {t : 𝔸} {B N : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    RelRev M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  proof_of_step hR hst hd hw hc

/-- A step of the pool, as a step beside `g`, with the pool after it related. -/
theorem gstep {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : RelRev M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w)) (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ RelRev M sem t₀ g D' σs' w' σ' :=
  proof_gstep hR hF hst hd hdw hw hc

/-- A step of the pool that is not an action of the model, as a step beside `g`. -/
theorem gstep' {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : RelRev M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ RelRev M sem t₀ g D' σs' w σ' :=
  proof_gstep' hR hF hst hd hdw hnb hc

/-- A thread of the pool that has ended leaves the pool, by a step that the scheduler does not
see. -/
theorem leave (hR : RelRev M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t :=
  proof_leave hR ht he

/-- If all the threads have ended for the scheduler, the pool comes to a pool with no thread, by
steps that the scheduler does not see. -/
theorem flush (hR : RelRev M sem t₀ g D σs w σ) (hdone : ∀ i tr, σs.tree i = some tr → Ended tr) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧ σ'.pool.dom = ∅ :=
  proof_flush hR hdone

/-- **Forward.**  A step of the scheduler whose names avoid the names known is a step of the pool
with its parts, to a related pool.  Before it the pool may take a step that the scheduler does
not see: at a `join`, the child leaves the pool. -/
theorem forward {B : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      RelRev M sem t₀ g D' σs' w' σ' :=
  proof_forward hR hs hd

/-- A step of the pool with its parts is a step that the scheduler does not see, after which the
pool has one thread less; or it is a step of the scheduler, to a related configuration. -/
theorem backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : RelRev M sem t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ RelRev M sem t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRev M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  proof_backward_step hR hFz hst hd

/-- **Backward.**  A step of the pool beside `g` is a step that the scheduler does not see, after
which the pool has one thread less; or it is a step of the scheduler, to a related
configuration. -/
theorem backward {B : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ RelRev M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRev M sem t₀ g D' σs' w' σ' :=
  proof_backward hR h

end RelRev

end Pool

end SSA
