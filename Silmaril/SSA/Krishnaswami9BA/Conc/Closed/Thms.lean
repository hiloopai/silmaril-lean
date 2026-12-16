module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Closed.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Closed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- (T1′) for a valid region, in the partial mode.  From a state of `Pre`, which as a part with
`obs(⊤, ∅)` is in `P`, no run of the scheduler faults, and at an exit every thread has ended and
the main thread has a part of `Q`. -/
theorem CValidReg9BA.run_triple [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
    {r : CTm9BA T [] .nil (.arr A) .reg} (hr : CValidReg9BA (.arr A Q φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidReg9BA.proof_run_triple hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOn9BA.run_triple [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidReg9BA.run_triple hE hW1 (CDerOn9BA.valid_std hE hI hW1 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask. -/
theorem CDer9BA.run_triple [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer9BA Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidReg9BA.run_triple hE hW1 (CDer9BA.valid_std hE hI hW1 hL hSg E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the partial mode, in the machine of the model with every ghost step. -/
theorem CDerOn9BA.run_triple_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerOn9BA.run_triple hE hI hW1 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer9BA.run_triple_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer9BA Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDer9BA.run_triple hE hI hW1 hL hSg E₀ hLaw hK hDet hU h hPre)

/-- (T1′) for a valid region, in the total mode.  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.  From a
state of `Pre`, which as a part with `obs(⊤, ∅)` is in `P`, no run of the scheduler faults, none is
infinite, none ends in a deadlock, and at an exit every thread has ended and the main thread has a
part of `Q`. -/
theorem CValidRegT9BA.run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
    {r : CTm9BA T [] .nil (.arr A) .reg}
    (hr : CValidRegT9BA (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegT9BA.proof_run_tripleTotal hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the total mode. -/
theorem CDerOn9BA.run_tripleTotal [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegT9BA.run_tripleTotal hE hW1 (CDerOn9BA.valid_std hE hI hW1 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer9BA.run_tripleTotal [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer9BA Sg 𝓔 Ax (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegT9BA.run_tripleTotal hE hW1 (CDer9BA.valid_std hE hI hW1 hL hSg E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the total mode, in the machine of the model with every ghost step. -/
theorem CDerOn9BA.run_tripleTotal_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerOn9BA.run_tripleTotal hE hI hW1 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer9BA.run_tripleTotal_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTm9BA T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer9BA Sg 𝓔 Ax (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  I.mt_sub.withSched.tripleTotal (CDer9BA.run_tripleTotal hE hI hW1 hL hSg E₀ hLaw hK hDet hU h hPre)

end Ref

end SSA
