module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Conc.TotClEnd.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd.Std.TotClEnd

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

/-- **The end theorem for (T⇓), at the standard model.**  A closed program valid for (T⇓) with
the stoup `(x : A) ⇒ obs(⊤, ∅) ∗ Q` has the total triple at the scheduler from the states of
`P`. -/
theorem scTotCl_run_tripleTotal_std {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx}
    {P : CAssn (thr 𝔸) []} {r : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    (hv : (scTotCl (thr 𝔸)).ValidReg (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P)
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  proof_scTotCl_run_tripleTotal_std hv hPre

end SC.Std

end SSA
