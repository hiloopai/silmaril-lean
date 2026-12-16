module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Closed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Closed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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
theorem CValidRegD16.run_triple [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
    {r : CTmD16 T [] (.arr A) .reg} (hr : CValidRegD16 (.arr A Q φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.proof_run_triple hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOnD16.run_triple [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.run_triple hE hW1 (CDerOnD16.valid_std hE hI hW1 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask. -/
theorem CDerD16.run_triple [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerD16 Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.run_triple hE hW1 (CDerD16.valid_std hE hI hW1 hL hSg E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the partial mode, in the machine of the model with every ghost step. -/
theorem CDerOnD16.run_triple_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerOnD16.run_triple hE hI hW1 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDerD16.run_triple_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerD16 Sg 𝓔 Ax (.reg .part (.arr A Q φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  I.mt_sub.withSched.triple (CDerD16.run_triple hE hI hW1 hL hSg E₀ hLaw hK hDet hU h hPre)

/-- The postcondition of the main thread in the total mode is equivariant. -/
theorem supports_exitPostTD16 {A : S.Ty} (Q : CAssnD16 T [A]) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (exitPostTD16 Q) :=
  proof_supports_exitPostTD16 Q

/-- (T1′) for a valid region, in the total mode.  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.  From a
state of `Pre`, which as a part with `obs(⊤, ∅)` is in `P`, no run of the scheduler faults, none is
infinite, none ends in a deadlock, and at an exit every thread has ended and the main thread has a
part of `Q`. -/
theorem CValidRegTD16.run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
    {r : CTmD16 T [] (.arr A) .reg}
    (hr : CValidRegTD16 (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.proof_run_tripleTotal hE hW1 hr hPre

/-- (T1′) for a derivable judgement, in the total mode. -/
theorem CDerOnD16.run_tripleTotal [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.run_tripleTotal hE hW1 (CDerOnD16.valid_std hE hI hW1 hL hSg hR hR' h).1 hPre

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDerD16.run_tripleTotal [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerD16 Sg 𝓔 Ax (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.run_tripleTotal hE hW1 (CDerD16.valid_std hE hI hW1 hL hSg E₀ hLaw hK hDet hU h).1 hPre

/-- (T1′) in the total mode, in the machine of the model with every ghost step. -/
theorem CDerOnD16.run_tripleTotal_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerOnD16.run_tripleTotal hE hI hW1 hL hSg hR hR' h hPre)

/-- The same for all the rules, from an equality of thread trees that satisfies the laws that are
not laws of threads and keeps the predicates of effects. -/
theorem CDerD16.run_tripleTotal_model [Nonempty T.Fml] {Sg : SpecsD16 I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    (E₀ : EqSemD16 T) (hLaw : E₀.Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    (hDet : E₀.DetSound (EffSemD16.std hE hI hW1 hL)) (hU : E₀.Unif)
    {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx}
    {P : CAssnD16 T []} {r : CTmD16 T [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerD16 Sg 𝓔 Ax (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.M.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  I.mt_sub.withSched.tripleTotal (CDerD16.run_tripleTotal hE hI hW1 hL hSg E₀ hLaw hK hDet hU h hPre)

end Ref

end SSA
