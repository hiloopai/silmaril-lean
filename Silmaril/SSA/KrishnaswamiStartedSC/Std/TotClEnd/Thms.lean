module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Std.TotClEnd.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Std/TotClEnd.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded SC guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).

Apply the guarded end theorem to the standard heap and scheduler.
-/

public section

namespace SSA.V933cfb5a.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.V5f8fd950.Ref (scTotCl scTotCl_run_tripleTotal)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A guarded total exit type with the empty-lockset token gives a framed total triple. -/
theorem scTotCl_run_tripleTotal_std {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx}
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

end SSA.V933cfb5a.SC.Std
