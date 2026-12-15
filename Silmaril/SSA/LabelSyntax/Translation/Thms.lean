module

public import Silmaril.SSA.LabelSyntax.Defs
public import Silmaril.SSA.Krishnaswami.EEC.Dual.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Embed.Thms

/-!
# Quoted programs through Neel Krishnaswami's translations

These new examples compute with the original translations of *ssa-v2*,
`notes/lambda-iter-and-eec.md` §§3.1–3.2 and 4.1–4.3.
-/

public section

open SSA
open scoped Silmaril.SSA.LabelSyntax

namespace Silmaril.SSA.LabelSyntax.Translation

variable {S : Sig} {Γ : Ctx S} {A B : S.Ty}

/-- CPS passes the result of an effectful instruction to the exit label. -/
theorem cps_instruction (f : S.EOp) :
    (iter% [a] { eop(f, a) } : Tm S .imp (S.esrc f :: Γ) (S.etrg f)).C
        (lab% [x] [k] { call(k, x) } : Reg S _ (.arr (S.etrg f))) =
      lab% [a] [k] { let x := eop(f, a); call(k, x) } := by
  simp only [Tm.C, Tm.Cren, LTm.subst₁, LTm.subst, LTm.wk₁, LTm.ren, Tm.ren, Tm.subst,
    Subst.cons, Subst.lift, Ren.lift, Ren.id, Tm.up]

/-- The direct translation of the same label region keeps the instruction binding. -/
theorem direct_instruction (f : S.EOp) :
    (lab% [a] [k] { let x := eop(f, a); call(k, x) } :
      Reg S (S.esrc f :: Γ) (.arr (S.etrg f))).D =
      iter% [a] { let x := eop(f, a); x } := by
  simp only [LTm.D, Tm.subst₁, Tm.subst, Subst.cons, Tm.up]

/-- The label embedding passes a continuation to the EEC instruction. -/
theorem embed_label_instruction (f : S.EOp) :
    (lab% [a] [k] { let x := eop(f, a); call(k, x) } :
      Reg S (S.esrc f :: Γ) (.arr (S.etrg f))).toCmp =
      eec% [a] [k] { opl(f, a, fun x => call(k, x)) } := rfl

/-- The direct embedding consumes the tensor's unit before running the instruction. -/
theorem embed_direct_instruction (f : S.EOp) :
    (iter% [a] { eop(f, a) } : Tm S .imp (S.esrc f :: Γ) (S.etrg f)).E =
      eec% [a] [] { let ⟨x, z⟩ := tens(a, ()); let () := z; eop(f, x) } := rfl

/-- Product elimination preserves component order in the value embedding. -/
theorem embed_swap :
    (iter% [p] { let (x, y) := p; (y, x) } :
      Tm S .pure (.prod A B :: Γ) (.prod B A)).toVal =
      eecVal% [p] { let (x, y) := p; (y, x) } := rfl

/-- Dualizing the loop that exits immediately selects the exit in the label fixed point. -/
theorem dual_loop {Δ : EEC.Ctx S} (X : EEC.VTy S.Base) :
    (eec% [] [input] { loop [.ret X, .ret X] state := input; inl(state) } :
      EEC.Cmp S Δ (some (.F X)) (.F X)).dc =
      eec% [] [exit] { fix [.arr X.dv, .arr X.dv] both := exit; fst(both) } := by
  simp only [EEC.Cmp.dc_iter, EEC.Cmp.dc_stoup, EEC.Cmp.dc_inl, EEC.Cmp.ssubst, EEC.Cmp.fixAt_rfl]

/-- A linear map that projects the second component becomes an injection in the other direction. -/
theorem dual_projection {Δ : EEC.Ctx S} (P Q : EEC.CTy S.Base) :
    (eecVal% [] { lin z => snd(z) } : EEC.Val S Δ (.lolli (.with_ P Q) Q)).dv =
      eecVal% [] { lin z => inr(z) } := by
  simp only [EEC.Val.dv_llam, EEC.Cmp.dc_snd, EEC.Cmp.dc_stoup, EEC.Cmp.ssubst]

end Silmaril.SSA.LabelSyntax.Translation
