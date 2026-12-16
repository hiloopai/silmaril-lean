module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLawComm.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRo.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolRoCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqPoolRoCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy}

/-- The effect clause at `ro`, with the predicates of the model: the first segment is read-only,
and each of its ends is an exit. -/
theorem EffAtRev.roSeg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAtRev (EffSem.std hE hI hW1 hL) .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.RoSeg D c q.1.1 :=
  ⟨(Machine.PiSafeRev.unfold h).seg, fun D' e h' hx => by
    obtain ⟨x, rfl, -⟩ := h.ro_ends hqD D' e h' hx
    exact ⟨x, rfl⟩⟩

/-- A region valid in the total mode: its first segment has no run that diverges from the part
alone. -/
theorem CValidRegTRev.not_diverges_cut (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {L : LTyR T.parts Γ l} {c : CTm T Γ l .reg} {P : CAssn T Γ}
    (hv : CValidRegTRev L c P) {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) :
    ¬ I.Mt.Diverges (Tree.cut (c.den γ)) q.1.1 :=
  CValidRegTRev.proof_not_diverges_cut hE hI hW1 hv hq hD hqD

/-- The effect clause of a region, at an effect that has `ro`, with the predicates of effects of
the model: the region is read-only at each part of its precondition. -/
theorem CEffRegRev.roReg {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
    {hL : ∀ a, I.mach.LocalAct a} {L : LTyR T.parts Γ k} {c : CTm T Γ k .reg} {P : CAssn T Γ}
    {δ : Fx} (h : CEffRegRev (EffSem.std hE hI hW1 hL) L c P δ) (hδ : δ.has .ro) : CRoReg c P :=
  fun γ q hq D hD hqD => EffAtRev.roSeg (h .ro hδ γ q hq D hD hqD) hqD

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **`discard`.**  The region that is left out is read-only, and valid in the total mode: its
first segment ends. -/
theorem PoolEqAt.discardRev {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Lc : LTyR T.parts Γ (.arr A)} {c : CTm T Γ (.arr A) .reg} (r : CTm T Γ l .reg)
    (hro : CRoReg c P) (htot : CValidRegTRev Lc c P)
    (hv : CValidRegRev L (.slet (.lam r.wk) c) P) (hv' : CValidRegRev L r P) :
    PoolEqAt (.slet (.lam r.wk) c) r P :=
  PoolEqAt.proof_discardRev hE hI hW1 hL r hro htot hv hv'

/-- **`duplicate`.**  It does not need `det`: the result of a read-only first segment is fixed by
the part. -/
theorem PoolEqAt.duplicateRev {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {c : CTm T Γ (.arr A) .reg} (r : CTm T (A :: A :: Γ) l .reg) (hro : CRoReg c P)
    (hv : CValidRegRev L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidRegRev L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAt (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  PoolEqAt.proof_duplicateRev hE hI hW1 hL r hro hv hv'

/-- **`commute-ro`.**  The two regions are read-only at the one precondition; each leaves the
part, so the second starts where the first did. -/
theorem PoolEqAt.commuteRoRev {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
    {c₁ : CTm T Γ (.arr A) .reg} {c₂ : CTm T Γ (.arr B) .reg} (r : CTm T (B :: A :: Γ) l .reg)
    (hro₁ : CRoReg c₁ P) (hro₂ : CRoReg c₂ P)
    (hv : CValidRegRev L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidRegRev L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P) :
    PoolEqAt (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P :=
  PoolEqAt.proof_commuteRoRev hE hI hW1 hL r hro₁ hro₂ hv hv'

end Laws

end Ref

end SSA
