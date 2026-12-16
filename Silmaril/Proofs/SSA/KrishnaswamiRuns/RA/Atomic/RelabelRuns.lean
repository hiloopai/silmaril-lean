module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.RelabelRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelRuns.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : Graded.CEffAlg (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}

theorem proof_outR_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env [])))),
          Views.init V) m =
      outR (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (r.er.den (Std.thrD16 𝔸)
          ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env [])))), Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env [])))),
          Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (r.er.den (Std.thrD16 𝔸)
          ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env [])))), Views.init V) m := by
  obtain ⟨h1, h2, h3⟩ := Graded.outR_er_std h𝓔 hR hR' h hPre hp hcur hj
  exact ⟨((Atomic.outR_inStageG (hasSupp_forget_den r) _ _).trans h1).trans
      (Atomic.outR_inStageG (hasSupp_er_den r) _ _).symm,
    fun hF => h2 ((Atomic.faults_inStageG_iff (hasSupp_forget_den r)).1 hF),
    fun hF => h3 ((Atomic.faults_inStageG_iff (hasSupp_er_den r)).1 hF)⟩

end Std

end RAV

end SSA
