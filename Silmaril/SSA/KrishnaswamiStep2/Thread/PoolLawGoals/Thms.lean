module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolGoals.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The side condition of `fork-first` at trees: the child, valid in the total mode at
`(obs(n, ∅) ∗ P) ∧ Φ`, is safe in the total mode with each part of `P` below a part of a precondition
that entails `Φ`.  It is `forkFirst_totT` at the safety clause of the judgement. -/
theorem forkFirst_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ} (P Q : FmlIn T Γ)
    {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ} (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).ValidSeg Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O :=
  proof_forkFirst_tot hW1 P Q hΦ hent hct hq hD hqD

/-- The field `forkFirst` of `PoolThreadLawsS`. -/
theorem poolLawS_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).ValidSeg Es)
    (hv : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    Designated.SC.PoolEqAt (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  proof_poolLawS_forkFirst hE hI hW1 hL P Q d r hc hΦ hent hct hv hv'

/-- The side condition of `fork-past` at trees: `d`, valid in the total mode at `F`, is safe in the
total mode with what the parent keeps of a part of `P ∗ F`, for a `P` precise at that part.  It is
`forkPast_totT` at the safety clause of the judgement. -/
theorem forkPast_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ} {A : S.Ty} (P : FmlIn T Γ)
    {d : CTm T Γ ξ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
    (hdt : (CJudg.reg .tot Ld d F εd).ValidSeg Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D)
    (hPr : ∀ (p pc pc' : Part 𝔸 W T.Fml), pc ∈ T.sem (P.at γ) → pc' ∈ T.sem (P.at γ) →
      (∃ f, Join f pc p) → (∃ f, Join f pc' p) → pc = pc') :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O :=
  proof_forkPast_tot hW1 P hdt hq hD hqD hPr

/-- The field `forkPast` of `PoolThreadLawsS`. -/
theorem poolLawS_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).ValidSeg Es)
    (hv : CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    Designated.SC.PoolEqAt (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  proof_poolLawS_forkPast hE hI hW1 hL P Q c r hd hdt hv hv'

/-- **The goals for the laws of threads and locks hold** (equations.md 4.12), at a model whose
machine is equivariant, invents no name, and has only actions that do not consult the frame, with
(W1). -/
theorem poolThreadLawsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLawsS T Es 𝓔 :=
  proof_poolThreadLawsS hE hI hW1 hL Es 𝓔

end Ref

end SSA.Vff77e904
