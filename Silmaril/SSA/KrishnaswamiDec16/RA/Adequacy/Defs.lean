module

public import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Typed.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolHolesT3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A typed closed program and the equations, on the RA machine ((RA-T1′), (RA-E))

For an RA machine over the machine of threads of a model, `R : Over I.Mt Mem`.  The main
hypotheses are semantic (`CValidReg`, `PoolEqAt`); the theorems for derivable judgements are their
corollaries by the soundness of the SC calculus.

The four hypotheses on the machine of the model of the SC theorems are not taken: the RA machine
gives them (`RA/GhostBase.lean`, `Over.sc_w1`).

* `CValidReg.run_triple_ra`: **(RA-T1′), partial mode.**  A valid closed region, run by the RA pool
  from a memory `m` at a view that is current for the part of `m` over a state of the
  precondition: no run faults, so there is no race, and each exit is, erased, an outcome
  `νB. (x, h' · g)` where the main thread has a part of the postcondition in `h'`
  (`Over.PoolTriple`).
* `CValidRegT.run_tripleTotal_ra`: **(RA-T1′), total mode.**  Moreover no run of the RA pool
  diverges and none ends in a deadlock (`Over.PoolTripleTotal`).
* `RValidReg.run_triple_ra`, `RValidRegT.run_tripleTotal_ra`: the same from validity in the RA model
  (`RA/Typed.lean`), which is validity in the SC model.
* `CDerOn.run_triple_ra`, `CDerOn.run_tripleTotal_ra`: for a judgement derivable without the rules
  `eq-effect`.
* `PoolEqAt.ctxEq_ra`: **(RA-E).**  Two valid regions whose pools show the same at each part of the
  precondition are equal by programs with holes on the RA machine (`Over.CtxEq`): in any program
  with holes that is safe at the type, run by the RA pool, the two have the same `out_RA` after
  erase.  `CEqReg.ctxEq_ra`: for an equation that holds of the equality of pools.
* `CDerOn.ctxEq_inner_ra`, `CDerOn.ctxEq_thr_ra`: **every derivable equation of regions**, with the
  hypotheses of (T3) (`Conc/EqPoolHolesT3.lean`).
* `RAV.run_triple_std`, `RAV.run_tripleTotal_std`, `RAV.ctxEq_inner_std`: at the standard model,
  for the RA machine `overT 𝔸`, with no hypothesis on the machine.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-! ## (RA-E) -/

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}

/-- The equality of pools of a model with an RA machine over its machine of threads. -/
noncomputable abbrev eqPool : EqSemD16 T :=
  EqSemD16.pool T (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R)

/-- The standard meaning of the effects of a model with an RA machine over its machine of
threads. -/
noncomputable abbrev effStd : EffSemD16 I :=
  EffSemD16.std (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R)

end Eq

end Ref

end SSA
