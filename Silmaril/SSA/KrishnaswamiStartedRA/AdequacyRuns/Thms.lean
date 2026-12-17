module

public import Silmaril.SSA.KrishnaswamiStartedRA.GenericEnd.Thms
public import Silmaril.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl.Thms

/-!
# Standard RA termination from guarded soundness

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/AdequacyRuns.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a.RAV

open Designated Designated.Ref Designated.SC Nom SepAlg SSA.RAV
open V933cfb5a.SC.Std (poolEqRuns thr specs eff ax)
open Designated.SC.Std (model not_blocked)
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- At the standard model the guarded and level end theorems have the same type.
This proof uses guarded RA soundness and the author's native adequacy theorem. -/
theorem run_tripleTotal_std {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  Ref.raTotCl_run_tripleTotal_ra (T := thr 𝔸) (overT 𝔸) not_blocked (sound_ra_std hU h).1 hPre

end SSA.V933cfb5a.RAV
