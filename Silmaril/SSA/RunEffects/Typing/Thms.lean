module

public import Silmaril.SSA.RunEffects.Typing.Defs
public import Silmaril.SSA.RunEffects.Bounds.Thms

/-!
# Region and label subsumption by refinement

Independent proofs of Neel Krishnaswami's decisions 66 and 71 in
*ssa-v2*. The equation can be at a different output stoup. Total
mode retains the lower endpoint's total triple.
-/

public section

namespace SSA.RunEffects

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

theorem At.ret {x : I.lab l} (hx : supp x ⊆ D) (post : q ∈ L.at γ x)
    (fx : (L.fx x).has π) : At π L γ D (Tree.ret x) q :=
  let ⟨O,ho⟩ := Obs.exists_lockset q.2
  ⟨(Ro.ret (SSA.Ref.supports_ret_of hx)).holds π, .ret (SSA.Ref.supports_ret_of hx)
    (fun _ _ => ⟨⟨O, by rwa [ho], fun _ => ho⟩, fx⟩)⟩

theorem At.bot : At π L γ D ⊥ q :=
  ⟨Ro.bot.holds π, .bot _ _ _ _⟩

theorem Reg.subEff (h : Reg μ L r P δ) (weak : δ.le δ') : Reg μ L r P δ' :=
  ⟨h.1, fun π hp => h.2 π (weak.has hp)⟩

variable (hw : NomSepAlg.W1 A W)
include hw

/-- Both the predicate and its typed exit check go down the same order. -/
theorem At.lower (le : Pool.LeRet I.Mt T.sem D c d q.1) (h : At π L γ D d q) :
    At π L γ D c q :=
  ⟨Holds.lower le h.1, Pool.LeR.validRuns hw (fun _ _ _ _ _ _ he => he) le h.2⟩

theorem EffReg.lower (le : RegLe r r' P) (h : EffReg L r' P δ) : EffReg L r P δ :=
  fun π hp γ q hq D hd hk => At.lower hw (le γ q hq D hd hk) (h π hp γ q hq D hd hk)

theorem EffLab.lower (le : LabLe t t' N) (h : EffLab L t' N) : EffLab L t N :=
  fun π γ e hp q hq D hd hk => At.lower hw (le γ e q hq D hd hk) (h π γ e hp q hq D hd hk)

theorem Reg.sub (le : RegLe r r' P) (h : Reg .part L r' P δ) : Reg .part L r P δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.sub_le (scRuns_sub_leRet hw) le h.1, EffReg.lower hw le h.2⟩

theorem Lab.sub (le : LabLe t t' N) (h : Lab .part L t' N) : Lab .part L t N :=
  ⟨Designated.Ref.SafeRel.ValidLab.sub_le (scRuns_sub_leRet hw) le h.1, EffLab.lower hw le h.2⟩

theorem Reg.subTotal (le : RegLe r r' P) (safe : (scTot T).ValidReg L r P)
    (h : EffReg L r' P δ) : Reg .tot L r P δ :=
  ⟨safe, EffReg.lower hw le h⟩

theorem Lab.subTotal (le : LabLe t t' N) (safe : (scTot T).ValidLab L t N)
    (h : EffLab L t' N) : Lab .tot L t N :=
  ⟨safe, EffLab.lower hw le h⟩

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)

theorem RegLe.of_eq (eq : CEqReg (EqSem.poolR T he hi hw hl) L r r' P) : RegLe r r' P :=
  fun γ q hq D hd hk => (eq γ q hq D hd hk).2.2.1

theorem LabLe.of_eq (eq : CEqLab (EqSem.poolR T he hi hw hl) L t t' N) : LabLe t t' N :=
  fun γ e q hq D hd hk => (eq γ e q hq D hd hk).2.2.1

theorem Reg.eqEffect (eq : CEqReg (EqSem.poolR T he hi hw hl) L' r r' P)
    (h : Reg .part L r' P δ) : Reg .part L r P δ :=
  Reg.sub hw (RegLe.of_eq hw he hi hl eq) h

theorem Lab.eqEffect (eq : CEqLab (EqSem.poolR T he hi hw hl) L' t t' N)
    (h : Lab .part L t' N) : Lab .part L t N :=
  Lab.sub hw (LabLe.of_eq hw he hi hl eq) h

/-- Recover the one-way order from the standard choice presentation. -/
theorem RegLe.of_choice (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (eq : CEqReg (EqSem.poolR T he hi hw hl) L (CTm.choice r r') r' P) : RegLe r r' P :=
  let ⟨v,v',le⟩ := (ceqReg_poolR_le_iff he hi hw h0 hl).mp eq
  PoolLeAtR.leR v v' le

end SSA.RunEffects
