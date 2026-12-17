module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Conc.TotClEnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/TotClEnd.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (scTotCl scTotCl_run_tripleTotal)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_scTotCl_run_tripleTotal_std {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx}
    {P : CAssn (thr 𝔸) []} {r : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    (hv : (scTotCl (thr 𝔸)).ValidReg (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P)
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  scTotCl_run_tripleTotal SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 not_blocked hv hPre

end SC.Std

end SSA
