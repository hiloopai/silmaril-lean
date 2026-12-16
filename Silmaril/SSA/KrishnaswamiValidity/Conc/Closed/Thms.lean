module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffStd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Closed.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- (T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem Graded.CDerOn.run_triple [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidReg9BA.run_triple hE hW1 (Graded.CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask. -/
theorem Graded.CDer.run_triple [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDer Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidReg9BA.run_triple hE hW1 (Graded.CDer.valid_std hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the partial mode, in the machine of the model with every ghost step. -/
theorem Graded.CDerOn.run_triple_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (Graded.CDerOn.run_triple hE hI hW1 hL hSg h𝓔 hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem Graded.CDer.run_triple_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDer Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (Graded.CDer.run_triple hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hDet hU h hPre)

/-- (T1′) for a derivable judgement, in the total mode. -/
theorem Graded.CDerOn.run_tripleTotal [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegT9BA.run_tripleTotal hE hW1 (Graded.CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem Graded.CDer.run_tripleTotal [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDer Sg 𝓔 Ax (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegT9BA.run_tripleTotal hE hW1 (Graded.CDer.valid_std hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the total mode, in the machine of the model with every ghost step. -/
theorem Graded.CDerOn.run_tripleTotal_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  I.mt_sub.withSched.tripleTotal (Graded.CDerOn.run_tripleTotal hE hI hW1 hL hSg h𝓔 hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem Graded.CDer.run_tripleTotal_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : Graded.CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDer Sg 𝓔 Ax (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  I.mt_sub.withSched.tripleTotal (Graded.CDer.run_tripleTotal hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hDet hU h hPre)

end Ref

end SSA
