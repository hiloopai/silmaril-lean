module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.Adequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-! ## (RA-T1′) -/

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
  {r : CTmD16 T [] (.arr A) .reg} {Pre : Set W}

omit [Nonempty T.Fml] in
/-- A valid closed region is safe with each part of its precondition, as a tree of the pool that
does not stop its thread. -/
theorem CValidRegD16.safeRet (hr : CValidRegD16 (.arr A Q φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    Pool.SafeRetRev I.Mt T.sem (supp h) (r.den (PUnit.unit : I.env []))
      ((h, emp) : Part 𝔸 W T.Fml) :=
  CValidRegD16.proof_safeRet hr hh

/-- **(RA-T1′) for a valid region, in the partial mode.**  From a memory `p · g` at a view that
is current for `p`, with the erasure of `p` a state of `Pre`, which as a part with `obs(⊤, ∅)` is
in `P`: no run of the RA pool faults, so there is no race, and each exit is an outcome
`νB. (x, p' · g)` where every thread has ended, the main thread has a part of `Q` in the erasure
of `p'`, and the frame `g` is the same memory. -/
theorem CValidRegD16.run_triple_raB387 (hr : CValidRegD16 (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleF (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  RAV.safeRet_poolTripleF (sem := T.sem) (Machine.supports_plus (supports_exitPostD16 Q _))
    (fun h hh => ⟨supp h, subset_rfl, hr.safeRet (hPre h hh)⟩)
    (CValidRegD16.run_triple (mach_equivariant_of_over R) R.sc_w1 hr hPre)

omit [Nonempty T.Fml] in
/-- A valid closed region, run by the RA pool, keeps the frame as a memory: from `p · g` at a
view that is current for `p`, with the erasure of `p` a state of `Pre`, each run that exits ends
in a memory `p' · g`. -/
theorem CValidRegD16.exits_frame_ra (hr : CValidRegD16 (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  RAV.safeRet_exits_sub (sem := T.sem) (hr.safeRet (hPre _ hp)) hj hcur hex

/-- **(RA-T1′) for a valid region, in the total mode.**  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.
Moreover no run of the RA pool is infinite and none ends in a deadlock. -/
theorem CValidRegTD16.run_tripleTotal_raB387
    (hr : CValidRegTD16 (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalF (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.proof_run_tripleTotal_raB387 R hr hPre

/-- (RA-T1′) for a region that is valid in the RA model (`RValidReg`, `RA/Typed.lean`). -/
theorem RValidReg.run_triple_raB387
    (hr : RValidReg R (.arr A Q φ) (fun γ => r.den γ) (fun γ => P.sat γ))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleF (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.run_triple_raB387 R ((rValidReg_iff R).1 hr) hPre

/-- (RA-T1′) in the total mode for a region that is valid in the RA model (`RValidRegT`). -/
theorem RValidRegT.run_tripleTotal_raB387
    (hr : RValidRegT R (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) (fun γ => r.den γ)
      (fun γ => P.sat γ))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalF (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.run_tripleTotal_raB387 R ((rValidRegT_iff R).1 hr) hPre

variable {Sg : SpecsD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} {Rl : Bool → CRuleD16 → Prop} {ε : 𝓔.E []}

/-- (RA-T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOnD16.run_triple_raB387
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOnD16 Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleF (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.run_triple_raB387 R (CDerOnD16.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg hR hR' h).1 hPre

omit [Nonempty T.Fml] in
/-- A closed program with a derivable judgement, without `eq-effect`, keeps the frame as a
memory on the RA pool. -/
theorem CDerOnD16.exits_frame_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOnD16 Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  CValidRegD16.exits_frame_ra R (CDerOnD16.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hR hR' h).1 hPre hp hcur hj hex

/-- (RA-T1′) for a derivable judgement, in the total mode, without `eq-effect`. -/
theorem CDerOnD16.run_tripleTotal_raB387
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOnD16 Sg 𝓔 Ax Rl (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalF (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.run_tripleTotal_raB387 R (CDerOnD16.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg hR hR' h).1 hPre

end Closed

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

section Std

variable {𝓔 : CEffAlgD16 (Std.thrD16 𝔸)} {Ax : CAxD16 (Std.thrD16 𝔸)}
  {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) at the standard model, partial mode**: a closed program typed from the
specifications of the standard actions, on the RA machine `overT 𝔸`. -/
theorem run_triple_stdB387 (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTmD16 (Std.thrD16 𝔸) [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleF (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CDerOnD16.run_triple_raB387 (overT 𝔸) Std.specs_validD16 hR hR' h hPre

/-- **(RA-T1′) at the standard model, total mode.** -/
theorem run_tripleTotal_stdB387 (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTmD16 (Std.thrD16 𝔸) [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 (Std.specsD16 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsAD16 (Std.thrD16 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalF
      (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CDerOnD16.run_tripleTotal_raB387 (overT 𝔸) Std.specs_validD16 hR hR' h hPre

end Std

end RAV

end SSA
