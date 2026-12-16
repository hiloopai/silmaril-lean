module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Closed.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- (T1′) for a valid region, in the partial mode.  From a state of `Pre`, which as a part with
`obs(⊤, ∅)` is in `P`, no run of the scheduler faults, and at an exit every thread has ended and
the main thread has a part of `Q`. -/
theorem _root_.SSA.Designated.SC.CValidReg.run_triple [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] .nil (.arr A) .reg} (hr : CValidReg (.arr A Q φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  _root_.SSA.Designated.SC.CValidReg.proof_run_triple hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOn.run_triple [Nonempty T.Fml] {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidReg.run_triple hE hW1 (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask. -/
theorem CDer.run_triple [Nonempty T.Fml] {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidReg.run_triple hE hW1 (CDer.valid_std hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the partial mode, in the machine of the model with every ghost step. -/
theorem CDerOn.run_triple_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerOn.run_triple hE hI hW1 hL hSg h𝓔 hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer.run_triple_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDer.run_triple hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hDet hU h hPre)

/-- The postcondition of the main thread in the total mode is equivariant. -/
theorem supports_exitPostT {A : S.Ty} (Q : CAssn T [A]) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (exitPostT Q) :=
  proof_supports_exitPostT Q

/-- (T1′) for a valid region, in the total mode.  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.  From a
state of `Pre`, which as a part with `obs(⊤, ∅)` is in `P`, no run of the scheduler faults, none is
infinite, none ends in a deadlock, and at an exit every thread has ended and the main thread has a
part of `Q`. -/
theorem _root_.SSA.Designated.SC.CValidRegT.run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] .nil (.arr A) .reg}
    (hr : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  _root_.SSA.Designated.SC.CValidRegT.proof_run_tripleTotal hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the total mode. -/
theorem CDerOn.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegT.run_tripleTotal hE hW1 (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegT.run_tripleTotal hE hW1 (CDer.valid_std hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the total mode, in the machine of the model with every ghost step. -/
theorem CDerOn.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerOn.run_tripleTotal hE hI hW1 hL hSg h𝓔 hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I.toInterpretation}
    (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} (h𝓔 : 𝓔.ActValid) {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDer.run_tripleTotal hE hI hW1 hL hSg h𝓔
    E₀ hLaw hK hDet hU h hPre)

end Ref

end SSA.Designated
