module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed4.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed4.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-- Every fitting product has the given scheduler world as its first component. -/
theorem RelRuns.whole_eq (hR : RelRuns M sem t₀ g D σs w σ) {z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) :=
  RelRuns.proof_whole_eq hR hF

/-- No live entry of the related pool has an immediate thread fault. -/
theorem RelRuns.nofault (hR : RelRuns M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ¬ ThrFault M sem D c p (σ.tok.val t) :=
  RelRuns.proof_nofault hR ht

/-- State validity persists after a pool step fresh for the known names and world. -/
theorem RelRuns.valid_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : RelRuns M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    Valid M sem (SSA.Pool.Env.still X g) (fun _ => Set.univ) (fun _ => Set.univ) t₀
      (D ∪ N ∪ supp w, σ', PUnit.unit) :=
  RelRuns.proof_valid_step hR hF hst hd

/-- Only the main thread can be poised to return a value. -/
theorem RelRuns.ret_main {τ : Tok 𝔸 Fml} (hR : RelRuns M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ))
    {t : 𝔸} {x : X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p)) : t = t₀ :=
  RelRuns.proof_ret_main hR hF ht

/-- Preserve the relation given the next whole world and thread correspondence. -/
theorem RelRuns.of_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : RelRuns M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w))
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    RelRuns M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  RelRuns.proof_of_step hR hF hst hd hw hc

/-- Package a pool step as a step with fixed frame and extend the correspondence. -/
theorem RelRuns.gstep {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : RelRuns M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w)) (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ RelRuns M sem t₀ g D' σs' w' σ' :=
  RelRuns.proof_gstep hR hF hst hd hdw hw hc

/-- A non-base step needs no new whole-world witness. -/
theorem RelRuns.gstep' {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : RelRuns M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ RelRuns M sem t₀ g D' σs' w σ' :=
  RelRuns.proof_gstep' hR hF hst hd hdw hnb hc

/-- Remove an ended thread without changing the scheduler state or making names. -/
theorem RelRuns.leave (hR : RelRuns M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ RelRuns M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t :=
  RelRuns.proof_leave hR ht he

/-- If every scheduler tree has ended, empty the pool without making names. -/
theorem RelRuns.flush (hR : RelRuns M sem t₀ g D σs w σ)
    (hdone : ∀ i tr, σs.tree i = some tr → Ended tr) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRuns M sem t₀ g D' σs w σ' ∧ σ'.pool.dom = ∅ :=
  RelRuns.proof_flush hR hdone

/-- Match one scheduler pool step by an empty-label run followed by a step with the same fresh
names. -/
theorem RelRuns.forward {B : Finset 𝔸} (hR : RelRuns M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      RelRuns M sem t₀ g D' σs' w' σ' :=
  RelRuns.proof_forward hR hs hd

/-- A pool step is either a scheduler step or an empty-label step decreasing the live pool size. -/
theorem RelRuns.backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : RelRuns M sem t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ RelRuns M sem t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRuns M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  RelRuns.proof_backward_step hR hFz hst hd

/-- The same decreasing-size alternative holds for a packaged fixed-frame step. -/
theorem RelRuns.backward {B : Finset 𝔸} (hR : RelRuns M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ RelRuns M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRuns M sem t₀ g D' σs' w' σ' :=
  RelRuns.proof_backward hR h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A new output entry can only come from a thread poised to return. -/
theorem _root_.SSA.Pool.Step.out_mem_or_ret {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') {a : 𝔸}
    (ha : a ∈ σ'.out.dom) : a ∈ σ.out.dom ∨ ∃ x p, σ.pool.val a = some (Tree.ret x, p) :=
  SSA.Pool.Step.proof_out_mem_or_ret h ha

/-- Threadwise safety with main-only returns persists under a fixed-frame step. -/
theorem _root_.SSA.Pool.GoodQRev.gstep {B : Finset 𝔸} (hG : GoodQRev M sem (mainPost t₀) D σ g)
    (h : GStep M sem g D σ B D' σ') : GoodQRev M sem (mainPost t₀) D' σ' g :=
  SSA.Pool.GoodQRev.proof_gstep hG h

/-- Threadwise safety with main-only returns persists along a fixed-frame run. -/
theorem _root_.SSA.Pool.GoodQRev.runG {B : Finset 𝔸} (hG : GoodQRev M sem (mainPost t₀) D σ g)
    (h : RunG M sem g D σ B D' σ') : GoodQRev M sem (mainPost t₀) D' σ' g :=
  SSA.Pool.GoodQRev.proof_runG hG h

/-- Recover the threadwise relation if threadwise safety is supplied separately. -/
theorem RelRuns.toRel (hR : RelRuns M sem t₀ g D σs w σ) (hG : GoodQRev M sem (mainPost t₀) D σ g) :
    RelRev M sem t₀ g D σs w σ :=
  RelRuns.proof_toRel hR hG

/-- Threadwise safety and correspondence entail state validity beside the fixed frame. -/
theorem _root_.SSA.Pool.RelRev.toRuns
    (hR : RelRev M sem t₀ g D σs w σ) : RelRuns M sem t₀ g D σs w σ :=
  SSA.Pool.RelRev.proof_toRuns hR

/-- Use run validity to remove an ended thread while retaining threadwise safety. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.leave (hR : RelRev M sem t₀ g D σs w σ) {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t := by
  obtain ⟨D', σ', h1, h2, h3⟩ := hR.toRuns.leave ht he
  exact ⟨D', σ', h1, h2.toRel (hR.good.gstep h1), h3⟩

/-- Flush all ended threads and recover the threadwise relation. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.flush (hR : RelRev M sem t₀ g D σs w σ)
    (hdone : ∀ i tr, σs.tree i = some tr → Ended tr) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧ σ'.pool.dom = ∅ := by
  obtain ⟨D', σ', h1, h2, h3⟩ := hR.toRuns.flush hdone
  exact ⟨D', σ', h1, h2.toRel (hR.good.runG h1), h3⟩

/-- Specialize the forward simulation to the threadwise relation. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.forward {B : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      RelRev M sem t₀ g D' σs' w' σ' := by
  obtain ⟨D₁, σ₁, D', σ', h1, h2, h3⟩ := hR.toRuns.forward hs hd
  exact ⟨D₁, σ₁, D', σ', h1, h2, h3.toRel ((hR.good.runG h1).gstep h2)⟩

/-- Recover the threadwise relation on either branch of the backward simulation. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : RelRev M sem t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ RelRev M sem t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRev M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  SSA.ClosedRuns.SC.Pool.Rel.proof_backward_step hR hFz hst hd

/-- Specialize the backward simulation of a fixed-frame step to threadwise safety. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.backward {B : Finset 𝔸} (hR : RelRev M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ RelRev M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ RelRev M sem t₀ g D' σs' w' σ' :=
  SSA.ClosedRuns.SC.Pool.Rel.proof_backward hR h

end SC.Pool

end SSA

namespace SSA.SC.Pool.Step
export _root_.SSA.Pool.Step (out_mem_or_ret)
end SSA.SC.Pool.Step

namespace SSA.SC.Pool.GoodQ
export _root_.SSA.Pool.GoodQRev (gstep runG)
end SSA.SC.Pool.GoodQ

namespace SSA.SC.Pool.Rel
export _root_.SSA.Pool.RelRev (toRuns)
end SSA.SC.Pool.Rel
