module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Conc.ClosedBelow.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Std/ClosedBelow.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Transfer a derived total typing to the scheduler through a derived equation.
Full uniformity and total read-only invariance are required when enabled. -/
theorem CDerOn.run_tripleTotal_below_std {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (eff 𝔸).E []}
    (heq : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SSA.SC.CEqRegRuns.run_tripleTotal SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    (Vb0560279.SC.Std.CEq.sound_std_order_det hU hRoT (j := .reg L r r' P) heq)
    (Vb0560279.SC.Std.CDerOn.soundOrder_std_det hU hRoT ht).1 hPre

/-- Exclude the two rules at both flags to discharge the semantic hypotheses. -/
theorem CDerOn.run_tripleTotal_below_std_noRo {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ R b .fixUnif) (hRo : ∀ b, ¬ R b .roInv)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (eff 𝔸).E []}
    (heq : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CDerOn.run_tripleTotal_below_std (fun b h => absurd h (hU b)) (fun b h => absurd h (hRo b))
    heq ht hPre

end SC.Std

end SSA
