module

public import Silmaril.SSA.KrishnaswamiSyntax.RA.SafetyInst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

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

end SSA.Interpreted
