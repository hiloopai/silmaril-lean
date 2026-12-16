module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

theorem proof_raPart_validAt_iff :
    (raPart R T).ValidAt Post s c A ↔ (scPart T).ValidAt Post s c A := by
  rw [← (raSectPart R T).validAt]
  exact forall_congr' fun ρ => forall_congr' fun _ => forall_congr' fun D => forall_congr' fun _ =>
    ⟨fun h hK => (R.rSafeD_iff_const hK.1 hK.2.1 ((RAV.supp_fst_subset ρ.2.1).trans hK.2.2)).1
        (h hK),
      fun h hK => (R.rSafeD_iff_const hK.1 hK.2.1 ((RAV.supp_fst_subset ρ.2.1).trans hK.2.2)).2
        (h hK)⟩

end Ref

end SSA.Designated
