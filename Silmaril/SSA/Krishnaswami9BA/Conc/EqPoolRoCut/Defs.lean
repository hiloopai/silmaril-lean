module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolLawGhost.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffRo.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- A region valid in the total mode: its first segment has no run that diverges from the part
alone. -/
theorem CValidRegT9BA.not_diverges_cut (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {L : LTyRD16 T.parts Γ l} {c : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (hv : CValidRegT9BA L c P) {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) :
    ¬ I.Mt.Diverges (Tree.cut (c.den γ)) q.1.1 := by
  obtain ⟨m, O, hmO⟩ := exists_allows q.2
  exact Machine.SafeDTotRev.not_diverges_cut (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    trivial (hv γ q hq D hD hqD m O hmO) emp q.1.1 (join_emp _)

/-- The region `c` is read-only at each part of `P`: the first segment of its tree has `Ψ_ro`
there, and each of its ends is an exit. -/
def CRoReg9BA (c : CTm9BA T Γ ξ k .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RoSeg D (c.den γ) q.1.1

/-- The effect clause of a region, at an effect that has `ro`, with the predicates of effects of
the model: the region is read-only at each part of its precondition. -/
theorem CEffReg9BA.roReg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyRD16 T.parts Γ k} {c : CTm9BA T Γ ξ k .reg} {P : CAssnD16 T Γ}
    {δ : Fx} (h : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L c P δ) (hδ : δ.has .ro) : CRoReg9BA c P :=
  fun γ q hq D hD hqD => EffAtD16.roSeg (h .ro hδ γ q hq D hD hqD) hqD

end Ref

end SSA
