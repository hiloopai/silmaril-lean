module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Conc.ClosedBelow.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ClosedBelow.lean
   Revision a743ddf418004dd17b504a146be59e99a84b64d5. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Va743ddf4

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Transfer a derived total typing to the scheduler through a derived equation.
Full uniformity is required when enabled. -/
theorem CDerOn.run_tripleTotal_below_std {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (heq : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SSA.SC.CEqRegRuns.run_tripleTotal SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    (CEq.sound_std hU (j := .reg L r r' P) heq)
    (CDerOn.sound_std hU ht).1 hPre

/-- The historical no-ro corollary keeps its unused exclusion of ro-inv. -/
theorem CDerOn.run_tripleTotal_below_std_noRo {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ R b .fixUnif) (_hRo : ∀ b, ¬ R b .roInv)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (heq : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CDerOn.run_tripleTotal_below_std (fun b h => absurd h (hU b))
    heq ht hPre

/-- Krishnaswami’s `48b69ab84aa82be441c36f6c24e1a5456d05460a` corollary.
Exclude full uniformity at both flags. Read-only and effect transfer remain available. -/
theorem CDerOn.run_tripleTotal_below_std_noUnif {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ R b .fixUnif)
    {b : Bool} {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (heq : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  CDerOn.run_tripleTotal_below_std (fun b h => absurd h (hU b))
    heq ht hPre

end SC.Std

end SSA.Va743ddf4
