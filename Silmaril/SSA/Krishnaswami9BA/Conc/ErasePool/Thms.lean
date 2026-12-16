module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseDen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.ErasePool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ErasePool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

/-!
# Erasure, for pools: a safe program and its erasure have the same runs

The erasure of a term (`CTm.er`, `Conc/Erase.lean`) has no ghost code and no annotation; its tree
(`ETm.den`, `Conc/EraseDen.lean`) is the tree of the term with the formulas forgotten and the
ghost nodes erased (`CTm.den_er`).  A ghost step of the machine of threads that does not fault
leaves the memory as it was and makes no name.  So, by the simulation of `Thread/PoolErase.lean`,
the scheduler has the same `out` on the two, if no run of the term faults; and no run of the
erasure faults.

Nothing is asked of the erasure: it is not typed, and its tree has no formulas.  The hypothesis
on the term is semantic, so there is no restriction on the rules of a derivation.

* `Machine.withGhostT_ghost_nonempty`: a ghost step that does not fault has an outcome.
* `Model.mt_stutters`: the ghost steps of the machine of threads are ghost steps in the sense of
  `Machine.Stutters`.
* `CTm.out_er_of_not_faults`: **the theorem**, from "no run of the term faults".
* `CTm.out_er`: for a term whose tree is safe with the part `(h, ∅)`, from `h · g`.
* `CValidReg.out_er`: for a valid region, from each state of its precondition.
* `CDerOn.out_er`: for a typing derived with any rules, in either mode, if the two sides of each
  axiom are equal at the type when they are valid.  `CDerOn.out_er_noEqEffect`: for a typing
  derived without the rules `eq-effect`, with no hypothesis on the axioms.
* `CCtxDer.out_er_plug`: **by programs with holes**: a valid region in a typed context of the
  calculus and the erasure of the whole have the same `out`.

A loop whose body is only ghost code, `fix k. observe …; k`, is erased to `fix k. k`, whose tree
is `⊥`.  Both diverge.  In the simulation the pool of the erasure takes no step while the pool of
the term takes ghost steps, so nothing asks the erasure to make progress
(`PErases.diverges_left`); and the clause of `Tree.Erases` for an erased node asks that the ghost
nodes above a node of the erasure are finitely many only when the erasure is not `⊥`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- A ghost step of the machine of threads that does not fault has an outcome. -/
theorem withGhostT_ghost_nonempty {γ : GKind Srt} {𝓟 : GKind.Arg 𝔸 El W γ} {w : W}
    {O : Set (Res 𝔸 (GKind.Ret 𝔸 El γ × W))}
    (h : (M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) w = some O) :
    O.Nonempty :=
  proof_withGhostT_ghost_nonempty h

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

/-- **The ghost steps of the machine of threads are ghost steps**: one that does not fault leaves
the memory as it was, makes no name, and has an outcome. -/
theorem ModelD16.mt_stutters (I : ModelD16 𝔸 S W) (hW1 : NomSepAlg.W1 𝔸 W) :
    I.Mt.Stutters I.IsGhost :=
  ModelD16.proof_mt_stutters I hW1

section Out

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **Erasure, for pools.**  If no run of the scheduler on a term faults from `w`, the scheduler
has the same `out` on the term and on its erasure, from `w`; and no run on the erasure faults.
Nothing is asked of the term but that: no typing. -/
theorem CTm9BA.out_er_of_not_faults (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) {w : W}
    (hnf : ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  CTm9BA.proof_out_er_of_not_faults hE hW1 r γ hnf

variable [Nonempty T.Fml]

/-- **Erasure, for a safe program.**  A term whose tree is safe with the part `(h, ∅)`, and does
not stop its thread, and its erasure have the same `out` from `h · g`; and neither faults. -/
theorem CTm9BA.out_er (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} {h g w : W}
    (hs : Pool.SafeRetRev I.Mt T.sem D (r.den γ) ((h, emp) : Part 𝔸 W T.Fml)) (hh : supp h ⊆ D)
    (hj : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  CTm9BA.proof_out_er hE hW1 r γ hs hh hj

/-- **Erasure, for a valid region.**  A valid region and its erasure have the same `out`, from
each state `h · g` where `(h, ∅)` with a token is a part of the precondition at `γ`; and neither
faults. -/
theorem CValidReg9BA.out_er {r : CTm9BA T Γ ξ l .reg} (hv : CValidReg9BA L r P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  CValidReg9BA.proof_out_er hE hW1 hv γ hp hj

end Out

section Der

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **Erasure, for a typed region, without the rules `eq-effect`.**  A region typed in either
mode and its erasure have the same `out`, from each state of the precondition; and neither
faults. -/
theorem CDerOn9BA.out_er_noEqEffect {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {μ : Mode} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  CDerOn9BA.proof_out_er_noEqEffect hE hI hW1 hL hSg hR hR' h γ hp hj

/-- **Erasure by programs with holes.**  A valid region in a context of the calculus, typed
without the rules `eq-effect`, and the erasure of the whole have the same `out`, from each state
of the precondition of the context; and neither faults. -/
theorem CCtxDer9BA.out_er_plug {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}
    {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'} {r : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w :=
  CValidReg9BA.out_er hE hW1 (CCtxDer9BA.valid_plug hE hI hW1 hL hSg hR hR' hv hC) γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **Erasure, for a typed region.**  A region typed with any rules, in either mode, and its
erasure have the same `out`, from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition at `γ`; and neither faults.  The two sides of each axiom are to be equal at the type
when they are valid. -/
theorem CDerOn9BA.out_er {R : Bool → CRuleD16 → Prop} {μ : Mode} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  CDerOn9BA.proof_out_er hE hI hW1 hL hSg hAx h γ hp hj

end Der

end Ref

end SSA
