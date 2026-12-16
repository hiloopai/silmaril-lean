module

public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Closed.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- (T1′) for a valid region, in the partial mode.  From a state of `Pre`, which as a part with
`obs(⊤, ∅)` is in `P`, no run of the scheduler faults, and at an exit every thread has ended and
the main thread has a part of `Q`. -/
theorem CValidRegRev.run_triple [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg} (hr : CValidRegRev (.arr A Q φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidRegRev.proof_run_triple hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOnRev.run_triple [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidRegRev.run_triple hE hW1 (CDerOnRev.valid_std hE hI hW1 hW2 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask. -/
theorem CDerRev.run_triple [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    (E₀ : EqSemRev T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerRev Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidRegRev.run_triple hE hW1 (CDerRev.valid_std hE hI hW1 hW2 hL hSg E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the partial mode, in the machine of the model with every ghost step. -/
theorem CDerOnRev.run_triple_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerOnRev.run_triple hE hI hW1 hW2 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDerRev.run_triple_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    (E₀ : EqSemRev T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerRev Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerRev.run_triple hE hI hW1 hW2 hL hSg E₀ hLaw hK hDet hU h hPre)

/-- (T1′) for a valid region, in the total mode.  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.  From a
state of `Pre`, which as a part with `obs(⊤, ∅)` is in `P`, no run of the scheduler faults, none is
infinite, none ends in a deadlock, and at an exit every thread has ended and the main thread has a
part of `Q`. -/
theorem CValidRegTRev.run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg}
    (hr : CValidRegTRev (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegTRev.proof_run_tripleTotal hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the total mode. -/
theorem CDerOnRev.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegTRev.run_tripleTotal hE hW1 (CDerOnRev.valid_std hE hI hW1 hW2 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDerRev.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    (E₀ : EqSemRev T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerRev Sg 𝓔 Ax (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegTRev.run_tripleTotal hE hW1 (CDerRev.valid_std hE hI hW1 hW2 hL hSg E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the total mode, in the machine of the model with every ghost step. -/
theorem CDerOnRev.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerOnRev.run_tripleTotal hE hI hW1 hW2 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDerRev.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgRev T} {Ax : CAx T}
    (E₀ : EqSemRev T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSem.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerRev Sg 𝓔 Ax (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerRev.run_tripleTotal hE hI hW1 hW2 hL hSg E₀ hLaw hK hDet hU h hPre)

end Ref

end SSA
