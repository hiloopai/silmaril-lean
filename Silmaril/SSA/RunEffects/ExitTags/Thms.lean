module

public import Silmaril.SSA.RunEffects.ExitTags.Defs
public import Silmaril.SSA.RunEffects.Reservation.Thms

/-! Subsumption and migration for Neel Krishnaswami's §7.1 judgement.
Partial safety supplies the destination assertion independently of the tag. -/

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

theorem EffAtR.of_fixed (h : At π L γ D c q) : EffAtR π L D c q :=
  ⟨h.2.conseq (fun _ _ y => y.2) (fun _ => subset_rfl), UnitR.of_fixed h.1⟩

/-- Recover the combined post when safety and a public bound are available. -/
theorem EffAtR.to_fixed (h : EffAtR π L D c q)
    (valid : Pool.ValidRuns I.Mt T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D c q.1)
    (bound : Holds I.Mt T.sem (fun _ => ∅) D c q.1 π) : At π L γ D c q :=
  ⟨bound, valid.inter h.1⟩

theorem Reg.of_fixed (h : RunEffects.Reg μ L r P δ) : Reg μ L r P δ :=
  ⟨h.1, fun π hp γ q hq D hd hk => EffAtR.of_fixed (h.2 π hp γ q hq D hd hk)⟩

theorem Lab.of_fixed (h : RunEffects.Lab μ L t N) : Lab μ L t N :=
  ⟨h.1, fun π γ e hp q hq D hd hk => EffAtR.of_fixed (h.2 π γ e hp q hq D hd hk)⟩

theorem Reg.fixed_ro (h : Reg .part L r P δ) (ro : δ.ro) : RunEffects.Reg .part L r P δ :=
  ⟨h.1, fun π hp γ q hq D hd hk => (h.2 π hp γ q hq D hd hk).to_fixed (h.1 γ q hq D hd hk)
    (Ro.holds (h.2 .ro ro γ q hq D hd hk).2 π)⟩

theorem EffAtR.fixed_nb (h : EffAtR .nb L D c q)
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D c q.1) :
    At .nb L γ D c q :=
  h.to_fixed v (NbR.iff_nb.mp h.2)

theorem Reg.subEff (h : Reg μ L r P δ) (weak : δ.le δ') : Reg μ L r P δ' :=
  ⟨h.1, fun π hp => h.2 π (weak.has hp)⟩

variable (hw : NomSepAlg.W1 A W)
include hw


theorem EffAtR.lower (le : Pool.LeRet I.Mt T.sem D c d q.1) (h : EffAtR π L D d q) :
    EffAtR π L D c q :=
  ⟨le.validRuns hw (fun _ _ _ _ _ _ he => he) h.1, UnitR.lower le h.2⟩

theorem CEffReg.lower (le : RegLe r r' P) (h : CEffReg L r' P δ) : CEffReg L r P δ :=
  fun π hp γ q hq D hd hk => EffAtR.lower hw (le γ q hq D hd hk) (h π hp γ q hq D hd hk)

theorem CEffLab.lower (le : LabLe t t' N) (h : CEffLab L t' N) : CEffLab L t N :=
  fun π γ e hp q hq D hd hk => EffAtR.lower hw (le γ e q hq D hd hk) (h π γ e hp q hq D hd hk)

theorem Reg.sub (le : RegLe r r' P) (h : Reg .part L r' P δ) : Reg .part L r P δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.sub_le (scRuns_sub_leRet hw) le h.1, CEffReg.lower hw le h.2⟩

theorem Lab.sub (le : LabLe t t' N) (h : Lab .part L t' N) : Lab .part L t N :=
  ⟨Designated.Ref.SafeRel.ValidLab.sub_le (scRuns_sub_leRet hw) le h.1, CEffLab.lower hw le h.2⟩

theorem Reg.subTotal (le : RegLe r r' P) (safe : (scTot T).ValidReg L r P)
    (h : CEffReg L r' P δ) : Reg .tot L r P δ :=
  ⟨safe, CEffReg.lower hw le h⟩

theorem Lab.subTotal (le : LabLe t t' N) (safe : (scTot T).ValidLab L t N)
    (h : CEffLab L t' N) : Lab .tot L t N :=
  ⟨safe, CEffLab.lower hw le h⟩

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)

theorem Reg.eqEffect (eq : CEqReg (EqSem.poolR T he hi hw hl) L' r r' P)
    (h : Reg .part L r' P δ) : Reg .part L r P δ :=
  Reg.sub hw (RegLe.of_eq hw he hi hl eq) h

theorem Lab.eqEffect (eq : CEqLab (EqSem.poolR T he hi hw hl) L' t t' N)
    (h : Lab .part L t' N) : Lab .part L t N :=
  Lab.sub hw (LabLe.of_eq hw he hi hl eq) h

end SSA.RunEffects.Reserved
