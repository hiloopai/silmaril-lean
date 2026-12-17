module

public import Silmaril.SSA.KrishnaswamiStartedSC.Std.TotCl.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Std.TotClEnd.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Std/ClosedBelow.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded SC guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).

These scheduler statements are unchanged. Their proofs now use
the guarded equation transport and end theorem.
-/

public section

namespace SSA.V933cfb5a.SC.Std.CDerOn

open Designated Designated.Ref Designated.SC
open Designated.SC.Std (model)
open SSA.Ref (CRuleD16)
open SSA.Std (equivariantD16 noInventD16 localActD16 sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
include hU

/-- At either equation flag, total typing of the right-hand region suffices for the
scheduler triple of the left-hand region. The equation and typing may use different exits. -/
theorem run_tripleTotal_below_std
    {b : Bool} {A : sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (eff 𝔸).E []}
    (heq : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal (run (St.init (r.den .unit).forget))
      Pre (Machine.plus (exitPostT Q)) :=
  scTotCl_run_tripleTotal_std
    (V5f8fd950.SC.CEqRegRuns.totCl equivariantD16 noInventD16 Heap.w1 localActD16
      (Va743ddf4.SC.Std.CEq.sound_std hU (j := .reg L r r' P) heq) (sound_std hU ht).1) hPre

omit hU in
/-- Excluding `fixUnif` at both flags discharges the full uniformity premise. -/
theorem run_tripleTotal_below_std_noUnif (hU : ∀ b, ¬ R b .fixUnif)
    {b : Bool} {A : sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (eff 𝔸).E []}
    (heq : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal (run (St.init (r.den .unit).forget))
      Pre (Machine.plus (exitPostT Q)) :=
  run_tripleTotal_below_std (fun b h => absurd h (hU b)) heq ht hPre

end SSA.V933cfb5a.SC.Std.CDerOn
