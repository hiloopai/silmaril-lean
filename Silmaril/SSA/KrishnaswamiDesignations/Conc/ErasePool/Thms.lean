module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.ErasePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseDen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.ErasePool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ErasePool.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

/-- **The ghost steps of the machine of threads are ghost steps**: one that does not fault leaves
the memory as it was, makes no name, and has an outcome. -/
theorem Model.mt_stutters (I : Model 𝔸 𝒟 W) (hW1 : NomSepAlg.W1 𝔸 W) :
    I.Mt.Stutters I.IsGhost :=
  Model.proof_mt_stutters I hW1

section Out

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **Erasure, for pools.**  If no run of the scheduler on a term faults from `w`, the scheduler
has the same `out` on the term and on its erasure, from `w`; and no run on the erasure faults.
Nothing is asked of the term but that: no typing. -/
theorem CTm.out_er_of_not_faults (r : CTm T Γ ξ l .reg) (γ : I.env Γ) {w : W}
    (hnf : ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w :=
  CTm.proof_out_er_of_not_faults hE hW1 r γ hnf

variable [Nonempty T.Fml]

/-- **Erasure, for a safe program.**  A term whose tree is safe with the part `(h, ∅)`, and does
not stop its thread, and its erasure have the same `out` from `h · g`; and neither faults. -/
theorem CTm.out_er (r : CTm T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} {h g w : W}
    (hs : Pool.SafeRetRev I.Mt T.sem D (r.den γ) ((h, emp) : Part 𝔸 W T.Fml)) (hh : supp h ⊆ D)
    (hj : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w :=
  CTm.proof_out_er hE hW1 r γ hs hh hj

/-- **Erasure, for a valid region.**  A valid region and its erasure have the same `out`, from
each state `h · g` where `(h, ∅)` with a token is a part of the precondition at `γ`; and neither
faults. -/
theorem _root_.SSA.Designated.SC.CValidReg.out_er {r : CTm T Γ ξ l .reg} (hv : CValidReg L r P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w :=
  _root_.SSA.Designated.SC.CValidReg.proof_out_er hE hW1 hv γ hp hj

end Out

section Der

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **Erasure, for a typed region, without the rules `eq-effect`.**  A region typed in either
mode and its erasure have the same `out`, from each state of the precondition; and neither
faults. -/
theorem CDerOn.out_er_noEqEffect (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {μ : Mode} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w :=
  CDerOn.proof_out_er_noEqEffect hE hI hW1 hL hSg h𝓔 hR hR' h γ hp hj

/-- **Erasure by programs with holes.**  A valid region in a context of the calculus, typed
without the rules `eq-effect`, and the erasure of the whole have the same `out`, from each state
of the precondition of the context; and neither faults. -/
theorem CCtxDer.out_er_plug (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}
    {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'} {r : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T (C.plug r).er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T (C.plug r).er (I.cenv ξ γ)))) w :=
  CValidReg.out_er hE hW1 (CCtxDer.valid_plug hE hI hW1 hL hSg h𝓔 hR hR' hv hC) γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **Erasure, for a typed region.**  A region typed with any rules, in either mode, and its
erasure have the same `out`, from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition at `γ`; and neither faults.  The two sides of each axiom are to be equal at the type
when they are valid. -/
theorem CDerOn.out_er (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} {μ : Mode} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (ETm.den T r.er (I.cenv ξ γ)))) w :=
  CDerOn.proof_out_er hE hI hW1 hL hSg hAx h𝓔 h γ hp hj

end Der

end Ref

end SSA.Designated
