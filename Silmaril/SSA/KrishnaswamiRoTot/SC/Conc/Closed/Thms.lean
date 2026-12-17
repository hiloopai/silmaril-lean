module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EffStd.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/Closed.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem CDerOn.run_triple [Nonempty T.Fml] {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidReg.run_triple hE hW1 (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hA1 hR hR' h).1 hPre

theorem CDer.run_triple [Nonempty T.Fml] {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidReg.run_triple hE hW1
    (CDer.valid_std hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU h).1 hPre

theorem CDerOn.run_triple_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerOn.run_triple hE hI hW1 hL hSg h𝓔 hA1 hR hR' h hPre)

theorem CDer.run_triple_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDer.run_triple hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU h hPre)

theorem CDerOn.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegT.run_tripleTotal hE hW1 (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hA1 hR hR' h).1 hPre

theorem CDer.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegT.run_tripleTotal hE hW1
    (CDer.valid_std hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU h).1 hPre

theorem CDerOn.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerOn.run_tripleTotal hE hI hW1 hL hSg h𝓔 hA1 hR hR' h hPre)

theorem CDer.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax CRule.EqEffFalse (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDer.run_tripleTotal hE hI hW1 hL hSg h𝓔
    E₀ hA1 hLaw hK hDet hU h hPre)

end SSA.V029ee33c.Ref
