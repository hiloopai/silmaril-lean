module

public import Silmaril.SSA.KrishnaswamiRunTriples.RA.SafetyXRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.RA.SafetyXRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyXRun.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]

section Interp

variable {I : Interpretation 𝔸 𝒟 W} {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩}

variable {Er : RAV.Erasure 𝔸 W Mem} {MR₀ : Machine 𝔸 (I.sig.withView 𝔸) Mem₀}
  {MR : Machine 𝔸 (I.sig.withView 𝔸) Mem} {E : RAV.XFam 𝔸 I.sig Mem T.Fml}

/-- **A closed region that is valid in RA-safety with clauses, run by the pool.**  The pool runs
`MR₀` beside the machine `MR` of the parts; `Wx` is an extension of the world for the clauses.
From the memory of a whole `z = p · g` of which the extension holds with the empty part, at a view
`V` that is current for `p`, with the erasure of `p`, as a part with `obs(⊤, ∅)`, in the
precondition: no run of the pool faults.  A run that exits has an outcome `νB₁. (x₁, V₁, m₁)`
where `B₁` avoids `F`; `m₁` is the memory of a whole `z₁ = p' · g`, with the same `g`; `V ≤ V₁`;
and `p'` has the part `pm` of the main thread, with `(x₁, erase pm)` in the postcondition and
`V₁` current for `pm`.  `V₁` need not be current for the rest of `p'`, which the other threads,
the locks and the extension have left. -/
theorem xPart_run [Nonempty T.Fml] (MB : RAV.Beside MR₀ MR) (Wx : RAV.WExt MB E)
    (hE : MR₀.Equivariant) (hvg : RAV.ViewGrows MR₀) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hr : (xPart Er MR T E).ValidReg (.arr A Q φ) r P) {V : RA.View 𝔸} {p g z : Mem}
    (hp : (((Er.erase p, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hcur : Er.Cur V p) (hj : Join p g z) (hinv : Wx.Inv emp z) :
    ¬ RAV.RPoolFaults MR₀
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) (MB.mem z) ∧
      ∀ (B : Finset 𝔸) (x : I.ty A) (V' : RA.View 𝔸) (m' : Mem₀),
        RAV.RPoolExitsV MR₀
          (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) (MB.mem z)
          B x V' m' →
        ∀ F : Finset 𝔸, ∃ (B₁ : Finset 𝔸) (x₁ : I.ty A) (V₁ : RA.View 𝔸) (m₁ : Mem₀)
          (pm : Part 𝔸 Mem T.Fml) (p' z₁ : Mem),
          Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧ MB.mem z₁ = m₁ ∧
            Join p' g z₁ ∧ Sub pm.1 p' ∧ V ≤ V₁ ∧
            (x₁, Er.eraseP pm) ∈ exitQ Q (Obs.obs ⊤ ∅) ∧ Er.Cur V₁ pm.1 :=
  proof_xPart_run MB Wx hE hvg hr hp hcur hj hinv

end Interp

/-! ## Step 1 -/

section Step1

variable {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-- For a model, `exitPost` is `exitQ`. -/
theorem exitPost_eq_exitQ {A : S.Ty} (Q : CAssn T [A]) (o : Obs) : exitPost Q o = exitQ Q o :=
  rfl

/-- **Step 1 is the case with no clause.**  A closed region that is valid in the relation of
step 1 (`raPart`) has the triple of (RA-T1′) in the RA form, on the RA machine of the `Over`.  The
proof is the world with no extension; it does not use SC.  The conclusion is that of
`RValidReg.run_triple_ra` (`RA/Adequacy.lean`). -/
theorem raPart_run_triple [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}
    (hr : (raPart R T).ValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  proof_raPart_run_triple R hr hPre

end Step1

end Ref

end SSA.Designated
