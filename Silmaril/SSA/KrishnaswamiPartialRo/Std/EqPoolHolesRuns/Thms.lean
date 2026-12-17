module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Std.SoundRunsOrderLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHolesRuns.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V60339516

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.V60339516.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

/-- Silmaril reuses the derivation in the preceding rule set without `roInv`. -/
theorem prog3_eq_noRo (b : Bool) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetRoA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  Ref.CDerOn.ofPrevious (fun h => h.2 rfl) (Vff77e904.SC.Std.prog3_eq_noRo b)

/-- **The equation**, at the rules but `eq-effect`, `det`, `fix-unif` and `acquire₁`:
`prog3_eq_noRo` with more rules. -/
theorem prog3_eq (b : Bool) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Vff77e904.Ref.CRule.NoDetA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  (prog3_eq_noRo b).mono fun _ _ h => h.1

section

include hLaw hDet hU

theorem CEq.ctxEq_std_ofLaws {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
    (CEq.sound_std_ofLaws hLaw hDet hU (j := .reg L r r' P) h)

/-- (T3) for `out⁺`, on runs, on the equation of `SC/Std/EqExample.lean`, for rules that have those
of `CRule.NoDet`, with which it is derived. -/
theorem prog3_ctxEq_ofLaws (hR : ∀ b c, CRuleD16.NoDet c → R b c) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_ofLaws hLaw hDet hU ((prog3_eq false).mono fun b c h => hR b c ⟨h.1.1, h.2⟩)

end

omit hLaw in
/-- **(T3) for `out⁺` at the standard model, from the one soundness on runs, with the laws
proved.**  `CEq.ctxEq_std_ofLaws` with no hypothesis on the laws. -/
theorem CEq.ctxEq_std_ofDet (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.ctxEq_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU h

theorem prog3_ctxEq :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_ofDet (R := fun _ => CRuleD16.NoDetRo) (fun _ h => absurd rfl h.1.2.1)
    (fun _ h => absurd rfl h.1.2.2)
    ((prog3_eq_noRo false).mono fun _ _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)

end SC.Std

end SSA.V60339516
