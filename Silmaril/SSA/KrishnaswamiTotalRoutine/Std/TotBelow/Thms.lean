module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/TotBelow.lean
   Revision 1d6c8bd434038c55485d537832a945dc6a7d673c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16 scTotBelow scTot_validReg_below scTot_validLab_below)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
include hU

/-- R9. Standard soundness for the partial-only read-only rule gives
threadwise total region validity, hence validity below a total witness. -/
theorem CDerOn.sound_std_totBelow {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : V60339516.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (scTotBelow (thr 𝔸)).ValidReg L r P :=
  scTot_validReg_below (V60339516.SC.Std.CDerOn.sound_std hU h).1

/-- R9 for a derived total label typing in the same calculus. -/
theorem CDerOn.sound_std_totBelow_lab {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : V60339516.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (scTotBelow (thr 𝔸)).ValidLab L t M :=
  scTot_validLab_below (V60339516.SC.Std.CDerOn.sound_std hU h).1

end SSA.SC.Std
