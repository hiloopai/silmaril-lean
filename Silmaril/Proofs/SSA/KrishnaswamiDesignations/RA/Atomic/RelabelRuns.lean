module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.RelabelRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.EraseTyped.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelRuns.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.RAV

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_hasSupp_forget_den {A : Std.sigD16.Ty} (r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg) :
    HasSupp (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env []))) :=
  ⟨_, Tree.forget_supports (CTm.supports_den r _)⟩

theorem proof_hasSupp_er_den {A : Std.sigD16.Ty} (r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg) :
    HasSupp (ETm.den (SC.Std.thr 𝔸) r.er
      ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env []))) :=
  ⟨_, ETm.supports_den r.er _⟩

section Std

variable {𝓔 : CEffAlg (SC.Std.thr 𝔸)} {Ax : CAx (SC.Std.thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

theorem proof_outR_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env [])))),
          Views.init V) m =
      outR (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (ETm.den (SC.Std.thr 𝔸) r.er
          ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env [])))), Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env [])))),
          Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (ETm.den (SC.Std.thr 𝔸) r.er
          ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env [])))), Views.init V) m := by
  obtain ⟨h1, h2, h3⟩ := outR_er_std h𝓔 hR hR' h hPre hp hcur hj
  exact ⟨((Atomic.outR_inStageG (proof_hasSupp_forget_den r) _ _).trans h1).trans
      (Atomic.outR_inStageG (proof_hasSupp_er_den r) _ _).symm,
    fun hF => h2 ((Atomic.faults_inStageG_iff (proof_hasSupp_forget_den r)).1 hF),
    fun hF => h3 ((Atomic.faults_inStageG_iff (proof_hasSupp_er_den r)).1 hF)⟩

end Std

end RAV

end SSA.Designated
