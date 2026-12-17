module

public import Silmaril.SSA.KrishnaswamiEqEffect.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.RelabelRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.RA.Atomic.RelabelRuns

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Atomic/RelabelRuns.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open _root_.SSA.Designated.RAV.Atomic _root_.SSA.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

theorem run_triple_stage (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (hasSupp_forget_den r)).2
    (run_triple_std_seg h𝓔 hA1 hR hR' h hPre)

theorem run_tripleTotal_stage (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  (Atomic.poolTripleTotalV_inStageG_iff (hasSupp_forget_den r)).2
    (run_tripleTotal_std_seg h𝓔 hA1 hR hR' h hPre)

theorem outR_er_stage (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))),
          Views.init V) m =
      outR (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (r.erased.tree (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))), Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))),
          Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (r.erased.tree (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))), Views.init V) m :=
  proof_outR_er_stage h𝓔 hA1 hR hR' h hPre hp hcur hj

theorem run_triple_er_stage (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (r.erased.tree (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (Vff77e904.RAV.hasSupp_er_den r)).2 (run_triple_er_std h𝓔 hA1 hR hR' h hPre)

theorem run_tripleTotal_er_stage (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (r.erased.tree (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  (Atomic.poolTripleTotalV_inStageG_iff (Vff77e904.RAV.hasSupp_er_den r)).2
    (run_tripleTotal_er_std h𝓔 hA1 hR hR' h hPre)

end Std

end RAV

end SSA.Va743ddf4
