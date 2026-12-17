module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/Closed.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

His statements use the partial read-only rule. Silmaril obtains them
from his preceding results by inclusion of the revised derivations.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- (T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOn.run_triple [Nonempty T.Fml] {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  Vff77e904.Ref.CDerOn.run_triple hE hI hW1 hL hSg h𝓔 hA1 hR hR' h.toPrevious hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask. -/
theorem CDer.run_triple [Nonempty T.Fml] {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hA1 : 𝓔.NoAcquire1) (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg.lift 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  Vff77e904.Ref.CDer.run_triple hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU (CDer.toPrevious h) hPre

/-- (T1′) in the partial mode, in the machine of the model with every ghost step. -/
theorem CDerOn.run_triple_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  Vff77e904.Ref.CDerOn.run_triple_model hE hI hW1 hL hSg h𝓔 hA1 hR hR' h.toPrevious hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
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
    (h : CDer Sg.lift 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  Vff77e904.Ref.CDer.run_triple_model hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU (CDer.toPrevious h) hPre

/-- (T1′) for a derivable judgement, in the total mode. -/
theorem CDerOn.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  Vff77e904.Ref.CDerOn.run_tripleTotal hE hI hW1 hL hSg h𝓔 hA1 hR hR' h.toPrevious hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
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
    (h : CDer Sg.lift 𝓔 Ax (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  Vff77e904.Ref.CDer.run_tripleTotal hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU (CDer.toPrevious h) hPre

/-- (T1′) in the total mode, in the machine of the model with every ghost step. -/
theorem CDerOn.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  Vff77e904.Ref.CDerOn.run_tripleTotal_model hE hI hW1 hL hSg h𝓔 hA1 hR hR' h.toPrevious hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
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
    (h : CDer Sg.lift 𝓔 Ax (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  Vff77e904.Ref.CDer.run_tripleTotal_model hE hI hW1 hL hSg h𝓔 E₀ hA1 hLaw hK hDet hU (CDer.toPrevious h) hPre

end Ref

end SSA.V2cf150ea
