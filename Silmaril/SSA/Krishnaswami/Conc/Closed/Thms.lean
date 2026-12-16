module

public import Silmaril.SSA.Krishnaswami.Conc.Closed.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Closed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The scheduler over a machine that is another wherever it does not fault. -/
theorem _root_.SSA.Machine.Sub.withSched {S₀ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₀.Arg k)]
    [∀ k, Nominal 𝔸 (S₀.Ret k)] {M' M : Machine 𝔸 S₀ W} (h : M'.Sub M) :
    M'.withSched.Sub M.withSched :=
  _root_.SSA.Machine.Sub.proof_withSched h

/-- The postcondition of the main thread is equivariant. -/
theorem supports_exitPost {A : S.Ty} (Q : CAssn T [A]) (o : Obs) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (exitPost Q o) :=
  proof_supports_exitPost Q o

/-- (T1′) for a valid region, in the partial mode.  From a state of `Pre`, which as a part with
`obs(⊤, ∅)` is in `P`, no run of the scheduler faults, and at an exit every thread has ended and
the main thread has a part of `Q`. -/
theorem CValidReg.run_triple [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg} (hr : CValidReg (.arr A Q φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidReg.proof_run_triple hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOn.run_triple [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidReg.run_triple hE hW1 (CDerOn.valid_std hE hI hW1 hW2 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer.run_triple [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  CValidReg.run_triple hE hW1 (CDer.valid_std hE hI hW1 hW2 hL hSg E₀ hLaw hK h).1 hPre

/-- (T1′) in the partial mode, in the machine of the model with every ghost step. -/
theorem CDerOn.run_triple_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerOn.run_triple hE hI hW1 hW2 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer.run_triple_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDer.run_triple hE hI hW1 hW2 hL hSg E₀ hLaw hK h hPre)

/-- The postcondition of the main thread in the total mode is equivariant. -/
theorem supports_exitPostT {A : S.Ty} (Q : CAssn T [A]) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (exitPostT Q) :=
  proof_supports_exitPostT Q

/-- (T1′) for a valid region, in the total mode.  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.  From a
state of `Pre`, which as a part with `obs(⊤, ∅)` is in `P`, no run of the scheduler faults, none is
infinite, none ends in a deadlock, and at an exit every thread has ended and the main thread has a
part of `Q`. -/
theorem CValidRegT.run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg}
    (hr : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegT.proof_run_tripleTotal hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the total mode. -/
theorem CDerOn.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegT.run_tripleTotal hE hW1 (CDerOn.valid_std hE hI hW1 hW2 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer.run_tripleTotal [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CValidRegT.run_tripleTotal hE hW1 (CDer.valid_std hE hI hW1 hW2 hL hSg E₀ hLaw hK h).1 hPre

/-- (T1′) in the total mode, in the machine of the model with every ghost step. -/
theorem CDerOn.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerOn.run_tripleTotal hE hI hW1 hW2 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDer.run_tripleTotal_model [Nonempty T.Fml] {Sg : Specs I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    (E₀ : EqSem T) (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDer Sg 𝓔 Ax (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  I.mt_sub.withSched.tripleTotal (CDer.run_tripleTotal hE hI hW1 hW2 hL hSg E₀ hLaw hK h hPre)

end Ref

end SSA
