module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ThrSig.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelSound.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.RAV

namespace Atomic

open _root_.SSA.RAV.Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sigD16} {l : Std.sigD16.LTy}
  {L : LTyR (SC.Std.thr 𝔸).parts Γ l}
  {den : (SC.Std.model 𝔸).env Γ → (SC.Std.thr 𝔸).Tr ((SC.Std.model 𝔸).lab l)}
  {Pre : (SC.Std.model 𝔸).env Γ → Set (LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml)}
  {γ : (SC.Std.model 𝔸).env Γ} {D : Finset 𝔸} {V : RA.View 𝔸}
  {q : LPart 𝔸 (Mem 𝔸) (SC.Std.thr 𝔸).Fml}
  {c₁ : Tree (thrSigF 𝔸 (SC.Std.thr 𝔸).Fml (Std.asigD16 𝔸)).R ((SC.Std.model 𝔸).lab l)}

theorem proof_rSafeD_of_rValidReg (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁) :
    RSafeD (RAV.mach 𝔸) ((overT 𝔸).semUp (SC.Std.thr 𝔸).sem)
      ((overT 𝔸).upQ fun _ => postD L γ q.2)
      ((overT 𝔸).upS fun _ => (∅ : Set (Part 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml))) D V c₁ q.1 := by
  have h : RSafeD ((over 𝔸).machT (TyDen (Std.base 𝔸))) ((overT 𝔸).semUp (SC.Std.thr 𝔸).sem)
      ((overT 𝔸).upQ fun _ => postD L γ q.2)
      ((overT 𝔸).upS fun _ => (∅ : Set (Part 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml))) D V (den γ) q.1 :=
    hv γ D hγ V q hq hcur hV hqD
  rw [hc] at h
  exact (over 𝔸).rSafeD_ghost_iff.1 h

variable {Fam : Type} [Nominal 𝔸 Fam]

variable {g₀ z₀ : Part 𝔸 (Mem 𝔸) (SC.Std.thr 𝔸).Fml}

theorem RValidReg.proof_inStage_exits [Nonempty (SC.Std.thr 𝔸).Fml]
    (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁)
    (hj : Join q.1 g₀ z₀) (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z₀ ⊆ D) {B : Finset 𝔸} {x : (SC.Std.model 𝔸).lab l} {V' : RA.View 𝔸}
    {m' : Mem 𝔸}
    (hx : RPoolExitsV (SSA.RAV.Atomic.mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c₁)), Views.init V) z₀.1
      B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : (SC.Std.model 𝔸).lab l) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸)
      (p₁ : Part 𝔸 (Mem 𝔸) (SC.Std.thr 𝔸).Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        (x₁, (overT 𝔸).eraseP p₁) ∈ postD L γ q.2 ∧ (overT 𝔸).Cur V₁ p₁.1 := by
  obtain ⟨B₁, x₁, V₁, m₁, D₁, p₁, he, -, hp⟩ := Atomic.inStage_exits
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (proof_rSafeD_of_rValidReg hv hγ hq hcur hV hqD hc) hj hh hl hz hx
  exact ⟨B₁, x₁, V₁, m₁, p₁, he, hp.1, hp.2⟩

end Atomic

end RAV

end SSA.Designated
