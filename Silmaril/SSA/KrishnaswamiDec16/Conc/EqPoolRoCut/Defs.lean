module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLawGhost.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l k : S.LTy}

/-- The effect clause at `ro`, with the predicates of the model: the first segment is read-only,
and each of its ends is an exit. -/
theorem EffAtD16.roSeg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyRD16 T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAtD16 (EffSemD16.std hE hI hW1 hL) .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.RoSeg D c q.1.1 :=
  ⟨(Machine.PiSafeRev.unfold h).seg, fun D' e h' hx => by
    obtain ⟨x, rfl, -⟩ := h.ro_ends hqD D' e h' hx
    exact ⟨x, rfl⟩⟩

/-- A region valid in the total mode: its first segment has no run that diverges from the part
alone. -/
theorem CValidRegTD16.not_diverges_cut (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {L : LTyRD16 T.parts Γ l} {c : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (hv : CValidRegTD16 L c P) {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) :
    ¬ I.Mt.Diverges (Tree.cut (c.den γ)) q.1.1 := by
  obtain ⟨m, O, hmO⟩ := exists_allows q.2
  exact Machine.SafeDTotRev.not_diverges_cut (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    trivial (hv γ q hq D hD hqD m O hmO) emp q.1.1 (join_emp _)

/-- The region `c` is read-only at each part of `P`: the first segment of its tree has `Ψ_ro`
there, and each of its ends is an exit. -/
def CRoRegD16 (c : CTmD16 T Γ k .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RoSeg D (c.den γ) q.1.1

/-- The effect clause of a region, at an effect that has `ro`, with the predicates of effects of
the model: the region is read-only at each part of its precondition. -/
theorem CEffRegD16.roReg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyRD16 T.parts Γ k} {c : CTmD16 T Γ k .reg} {P : CAssnD16 T Γ}
    {δ : Fx} (h : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L c P δ) (hδ : δ.has .ro) : CRoRegD16 c P :=
  fun γ q hq D hD hqD => EffAtD16.roSeg (h .ro hδ γ q hq D hD hqD) hqD

end Ref

end SSA
