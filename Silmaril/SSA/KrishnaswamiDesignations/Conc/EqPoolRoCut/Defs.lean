module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolLawGhost.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRoCut.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- The effect clause at `ro`, with the predicates of the model: the first segment is read-only,
and each of its ends is an exit. -/
theorem _root_.SSA.Designated.SC.EffAt.roSeg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent}
    {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAt (EffSem.std hE hI hW1 hL) .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.RoSeg D c q.1.1 :=
  ⟨(Machine.PiSafeRev.unfold h).seg, fun D' e h' hx => by
    obtain ⟨x, rfl, -⟩ := h.ro_ends hqD D' e h' hx
    exact ⟨x, rfl⟩⟩

/-- A region valid in the total mode: its first segment has no run that diverges from the part
alone. -/
theorem _root_.SSA.Designated.SC.CValidRegT.not_diverges_cut (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {L : LTyR T.parts Γ l} {c : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hv : CValidRegT L c P) {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) :
    ¬ I.Mt.Diverges (Tree.cut (c.den γ)) q.1.1 := by
  obtain ⟨m, O, hmO⟩ := exists_allows q.2
  exact Machine.SafeDTotRev.not_diverges_cut (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    trivial (hv γ q hq D hD hqD m O hmO) emp q.1.1 (join_emp _)

/-- The region `c` is read-only at each part of `P`: the first segment of its tree has `Ψ_ro`
there, and each of its ends is an exit. -/
def CRoReg (c : CTm T Γ ξ k .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RoSeg D (c.den γ) q.1.1

/-- The effect clause of a region, at an effect that has `ro`, with the predicates of effects of
the model: the region is read-only at each part of its precondition. -/
theorem _root_.SSA.Designated.SC.CEffReg.roReg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent}
    {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyR T.parts Γ k} {c : CTm T Γ ξ k .reg} {P : CAssn T Γ}
    {δ : Fx} (h : CEffReg (EffSem.std hE hI hW1 hL) L c P δ) (hδ : δ.has .ro) : CRoReg c P :=
  fun γ q hq D hD hqD => EffAt.roSeg (h .ro hδ γ q hq D hD hqD) hqD

end Ref

end SSA.Designated
