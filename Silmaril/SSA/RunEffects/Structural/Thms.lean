module

public import Silmaril.SSA.RunEffects.Forget.Thms
public import Silmaril.SSA.RunEffects.EffectRules.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffEx.Thms
import Silmaril.Proofs.SSA.RunEffects.Structural

/-! Structural typing rules for Neel Krishnaswami’s §7.1 effect clauses.
Hiding an existentially bound name does not require a fitting start. -/

public section

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

variable {B : S.Ty}

theorem Lab.app {P : CAssn T (B :: Γ)} {t : CTm T Γ ξ l (.lab (.arr B))}
    (h : Lab μ L t (.arr B P δ)) (v : Tm S .pure ξ.ctx B) :
    Reg μ L (.app t v) (P.subst v.lg) δ :=
  Proofs.app h v

theorem Reg.lam {P : CAssn T (B :: Γ)} {r : CTm T (B :: Γ) ξ.c l .reg}
    (h : Reg μ L.wk r P δ) : Lab μ L (.lam r) (.arr B P δ) :=
  Proofs.lam h

theorem Reg.conseq {P' : CAssn T Γ} (h : Reg μ L r P δ) (a : P'.Entails P) : Reg μ L r P' δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.conseq h.1 a, fun π hp γ q hq => h.2 π hp γ q (a γ hq)⟩

theorem Lab.subEntry {N' : LTyR T.parts Γ k} (h : Lab μ L t N)
    (a : ∀ γ x, N'.at γ x ⊆ N.at γ x)
    (tag : ∀ γ x, (N'.at γ x).Nonempty → (N.fx x).le (N'.fx x)) : Lab μ L t N' :=
  ⟨Designated.Ref.SafeRel.ValidLab.sub h.1 a,
    fun π γ x hp q hq => h.2 π γ x ((tag γ x ⟨q, hq⟩).has hp) q (a γ x hq)⟩

theorem Reg.or {P' : CAssn T Γ} (h : Reg μ L r P δ) (h' : Reg μ L r P' δ) :
    Reg μ L r (P.or P') δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.or h.1 h'.1,
    fun π hp γ q hq => hq.elim (h.2 π hp γ q) (h'.2 π hp γ q)⟩

theorem Lab.meet {N' : LTyR T.parts Γ k} (h : Lab μ L t N) (h' : Lab μ L t N') :
    Lab μ L t (N.meet N') :=
  Proofs.meet h h'

theorem Reg.toPart (h : Reg μ L r P δ) : Reg .part L r P δ := by
  cases μ
  · exact h
  · exact ⟨fun γ => scPart_validAt_runs (scTot_forget (h.1 γ)), h.2⟩

theorem Lab.toPart (h : Lab μ L t N) : Lab .part L t N := by
  cases μ
  · exact h
  · exact ⟨fun γ x => scPart_validAt_runs (scTot_forget (h.1 γ x)), h.2⟩

private theorem safety_cons : (safety T μ).Cons := by
  cases μ <;> first | exact scRuns_cons | exact scTot_cons

private theorem safety_knMono : (safety T μ).KnMono := by
  cases μ <;> exact scRuns_knMono

/-- Safety supplies the inhabited-destination premise of tag conversion. -/
theorem EffAtR.narrow (h : EffAtR π L D c q)
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D c q.1)
    (tag : ∀ x, (L.at γ x).Nonempty → (L'.fx x).le (L.fx x)) : EffAtR π L' D c q :=
  ⟨(v.inter h.1).conseq (fun _ y ⟨⟨_, a⟩, hp⟩ => (tag y.1 ⟨_, a⟩).has hp) (fun _ => subset_rfl), h.2⟩

theorem Reg.narrow (h : Reg μ L r P δ) (a : ∀ γ x, L.at γ x ⊆ L'.at γ x)
    (tag : ∀ γ x, (L.at γ x).Nonempty → (L'.fx x).le (L.fx x)) : Reg μ L' r P δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.narrow safety_cons h.1 a, fun π hp γ q hq D hd hk =>
    (h.2 π hp γ q hq D hd hk).narrow (h.toPart.1 γ q hq D hd hk) (tag γ)⟩

theorem Lab.narrow (h : Lab μ L t N) (a : ∀ γ x, L.at γ x ⊆ L'.at γ x)
    (tag : ∀ γ x, (L.at γ x).Nonempty → (L'.fx x).le (L.fx x)) : Lab μ L' t N :=
  ⟨Designated.Ref.SafeRel.ValidLab.narrow safety_cons h.1 a, fun π γ x hp q hq D hd hk =>
    (h.2 π γ x hp q hq D hd hk).narrow (h.toPart.1 γ x q hq D hd hk) (tag γ)⟩

variable (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant)
include hw he

theorem EffAtR.forget {s : Finset A} (hc : Supports (↑D : Set A) c) (hp : supp q.1 ⊆ D)
    (h : EffAtR π L (D ∪ s) c q) : EffAtR π L D c q :=
  Proofs.forget hw he hc hp h

theorem CEffReg.ex {P : CAssn T (B :: Γ)} (h : CEffReg L.wk r.wkG P δ) : CEffReg L r P.ex δ :=
  Proofs.exReg hw he h

theorem CEffLab.ex {N : LTyR T.parts (B :: Γ) k} (h : CEffLab L.wk t.wkG N) : CEffLab L t N.ex :=
  Proofs.exLab hw he h

private theorem safety_forget : (safety T μ).Forget := by
  cases μ <;> first | exact scRuns_forget he hw | exact scTot_forget_names he hw

theorem Reg.ex {P : CAssn T (B :: Γ)} (h : Reg μ L.wk r.wkG P δ) : Reg μ L r P.ex δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.ex (safety_forget hw he) safety_knMono h.1, CEffReg.ex hw he h.2⟩

theorem Lab.ex {N : LTyR T.parts (B :: Γ) k} (h : Lab μ L.wk t.wkG N) : Lab μ L t N.ex :=
  ⟨Designated.Ref.SafeRel.ValidLab.ex (safety_forget hw he) safety_knMono h.1, CEffLab.ex hw he h.2⟩

end SSA.RunEffects.Reserved
