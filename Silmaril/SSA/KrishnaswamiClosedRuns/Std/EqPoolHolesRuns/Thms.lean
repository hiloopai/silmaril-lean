module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EqPoolHolesRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHolesRuns.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

open SSA.Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}

section WithLaws

variable
  (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)

include hLaw hDet hU hRoT

/-- (T3) Apply standard SC soundness at either flag, with the four enabled-rule checks. -/
theorem CEq.ctxEqR_std_order {b : Bool} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqRegRuns.ctxEqRuns equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    (CEq.sound_std_order hLaw hDet hU hRoT (j := .reg L r r' P) h)

/-- Compare the heap program with a direct exit when the selected rules contain `NoDet`. -/
theorem prog3_ctxEqR_order (hR : ∀ b c, CRuleD16.NoDet c → R b c) :
    SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem
      (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅ (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEqR_std_order hLaw hDet hU hRoT ((RunOrder.SC.Std.prog3_eq false).mono hR)

end WithLaws

/-- The standard law proof leaves checks for `det`, `fixUnif` and total `roInv` where enabled. -/
theorem CEq.ctxEqR_std_order_laws (hDet : ∀ b, R b .det → SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {b : Bool} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.ctxEqR_std_order (fun b _ => satOrder_std_laws b) hDet hU hRoT h

/-- For `NoDet`, this application of standard soundness requires total read-only invariance. -/
theorem prog3_ctxEqR_order_laws (hRoT : Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot) :
    SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem
      (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅ (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEqR_std_order_laws (R := fun _ => CRuleD16.NoDet) (fun _ h => absurd rfl h.2.1)
    (fun _ h => absurd rfl h.2.2) (fun _ _ => hRoT)
    (RunOrder.SC.Std.prog3_eq false)

end SC.Std

end SSA.V4b3f8f5b
