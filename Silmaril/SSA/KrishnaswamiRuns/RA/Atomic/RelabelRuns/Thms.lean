module

public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.RelabelRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.RA.Atomic.RelabelRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelRuns.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : Graded.CEffAlg (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **Erasure on the machine of the stage**: `Graded.outR_er_std` on `Atomic.machG 𝔸`.  A typed closed
program and its erasure, read in the stage, have the same `out_RA`, and neither faults. -/
theorem outR_er_stage (h𝓔 : 𝓔.ActValid)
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
          ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env [])))), Views.init V) m :=
  proof_outR_er_stage h𝓔 hR hR' h hPre hp hcur hj

/-- **(RA-T1′) for the erasure on the machine of the stage, partial mode**: `Graded.run_triple_er_std`
on `Atomic.machG 𝔸`. -/
theorem run_triple_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (r.er.den (Std.thrD16 𝔸)
        ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (hasSupp_er_den r)).2 (Graded.run_triple_er_std h𝓔 hR hR' h hPre)

/-- **(RA-T1′) for the erasure on the machine of the stage, total mode**:
`Graded.run_tripleTotal_er_std` on `Atomic.machG 𝔸`. -/
theorem run_tripleTotal_er_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsAD16 (Std.thrD16 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (r.er.den (Std.thrD16 𝔸)
        ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostTD16 Q) ∅)) :=
  (Atomic.poolTripleTotalV_inStageG_iff (hasSupp_er_den r)).2
    (Graded.run_tripleTotal_er_std h𝓔 hR hR' h hPre)

end Std

end RAV

end SSA
