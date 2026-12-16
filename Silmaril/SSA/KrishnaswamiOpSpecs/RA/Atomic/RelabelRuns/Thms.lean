module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Atomic.RelabelRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostMach.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.RA.SafetyInst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.RA.Atomic.RelabelRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelRuns.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.RAV _root_.SSA.Designated.RAV

/-! ## The theorems of step 1 for a typed closed program, on the machine of the stage -/

open _root_.SSA.Specified.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) on the machine of the stage, partial mode**: `run_triple_std` for the program read
in the stage, on `Atomic.machG 𝔸`. -/
theorem run_triple_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (hasSupp_forget_den r)).2 (run_triple_std h𝓔 hR hR' h hPre)

/-- **(RA-T1′) on the machine of the stage, total mode**: `run_tripleTotal_std` for the program
read in the stage, on `Atomic.machG 𝔸`. -/
theorem run_tripleTotal_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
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
    (run_tripleTotal_std h𝓔 hR hR' h hPre)

/-- **Erasure on the machine of the stage**: `outR_er_std` on `Atomic.machG 𝔸`.  A typed closed
program and its erasure, read in the stage, have the same `out_RA`, and neither faults. -/
theorem outR_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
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
        (St.init (Atomic.inStageG (r.er.den (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))), Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))),
          Views.init V) m ∧
      ¬ RPoolFaults (Atomic.machG 𝔸)
        (St.init (Atomic.inStageG (r.er.den (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))), Views.init V) m :=
  proof_outR_er_stage h𝓔 hR hR' h hPre hp hcur hj

/-- **(RA-T1′) for the erasure on the machine of the stage, partial mode**: `run_triple_er_std`
on `Atomic.machG 𝔸`. -/
theorem run_triple_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (r.er.den (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (hasSupp_er_den r)).2 (run_triple_er_std h𝓔 hR hR' h hPre)

/-- **(RA-T1′) for the erasure on the machine of the stage, total mode**:
`run_tripleTotal_er_std` on `Atomic.machG 𝔸`. -/
theorem run_tripleTotal_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (r.er.den (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  (Atomic.poolTripleTotalV_inStageG_iff (hasSupp_er_den r)).2
    (run_tripleTotal_er_std h𝓔 hR hR' h hPre)

end Std

end RAV

end SSA.Specified
