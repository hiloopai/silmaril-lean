module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.TotCl.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Std.ClosedBelow.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/ClosedBelow.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CDerOn.run_tripleTotal_below_std {R : Bool → CRule → Prop}
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {b : Bool} {A : sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (eff 𝔸).E []}
    (heq : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  V933cfb5a.SC.Std.scTotCl_run_tripleTotal_std
    (V5f8fd950.SC.CEqRegRuns.totCl equivariantD16 noInventD16 Heap.w1 localActD16
      (CEq.sound_std hU (j := .reg L r r' P) heq) (CDerOn.sound_std hU ht).1) hPre

theorem CDerOn.run_tripleTotal_below_std_noUnif {R : Bool → CRule → Prop}
    (hU : ∀ b, ¬ R b .fixUnif)
    {b : Bool} {A : sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (eff 𝔸).E []}
    (heq : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CDerOn.run_tripleTotal_below_std (fun b h => absurd h (hU b)) heq ht hPre

end SSA.V029ee33c.SC.Std
