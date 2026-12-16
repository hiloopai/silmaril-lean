module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.RelabelRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.EraseTyped.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.RA.Atomic.RelabelRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelRuns.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.RAV

/-! ## The theorems of step 1 for a typed closed program, on the machine of the stage -/

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The tree of a typed closed program has a finite support. -/
theorem hasSupp_forget_den {A : Std.sigD16.Ty} (r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg) :
    HasSupp (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env []))) :=
  proof_hasSupp_forget_den r

/-- The tree of the erasure of a typed closed program has a finite support. -/
theorem hasSupp_er_den {A : Std.sigD16.Ty} (r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg) :
    HasSupp (ETm.den (SC.Std.thr 𝔸) r.er
      ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env []))) :=
  proof_hasSupp_er_den r

section Std

variable {𝓔 : CEffAlg (SC.Std.thr 𝔸)} {Ax : CAx (SC.Std.thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) on the machine of the stage, partial mode**: `run_triple_std` for the program read
in the stage, on `Atomic.machG 𝔸`. -/
theorem run_triple_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (hasSupp_forget_den r)).2 (run_triple_std h𝓔 hR hR' h hPre)

/-- **(RA-T1′) on the machine of the stage, total mode**: `run_tripleTotal_std` for the program
read in the stage, on `Atomic.machG 𝔸`. -/
theorem run_tripleTotal_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsA (SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  (Atomic.poolTripleTotalV_inStageG_iff (hasSupp_forget_den r)).2
    (run_tripleTotal_std h𝓔 hR hR' h hPre)

/-- **Erasure on the machine of the stage**: `outR_er_std` on `Atomic.machG 𝔸`.  A typed closed
program and its erasure, read in the stage, have the same `out_RA`, and neither faults. -/
theorem outR_er_stage (h𝓔 : 𝓔.ActValid)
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
          ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env [])))), Views.init V) m :=
  proof_outR_er_stage h𝓔 hR hR' h hPre hp hcur hj

/-- **(RA-T1′) for the erasure on the machine of the stage, partial mode**: `run_triple_er_std`
on `Atomic.machG 𝔸`. -/
theorem run_triple_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (ETm.den (SC.Std.thr 𝔸) r.er
        ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (hasSupp_er_den r)).2 (run_triple_er_std h𝓔 hR hR' h hPre)

/-- **(RA-T1′) for the erasure on the machine of the stage, total mode**:
`run_tripleTotal_er_std` on `Atomic.machG 𝔸`. -/
theorem run_tripleTotal_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsA (SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (ETm.den (SC.Std.thr 𝔸) r.er
        ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  (Atomic.poolTripleTotalV_inStageG_iff (hasSupp_er_den r)).2
    (run_tripleTotal_er_std h𝓔 hR hR' h hPre)

end Std

end RAV

end SSA.Designated
