module

public import Silmaril.Logic.Isabelle.Logics.FOL.Quotation.Defs
public import Silmaril.Logic.Isabelle.Logics.ZF.Defs

/-! # Named set operations in first-order quotations -/

namespace Silmaril.Logic.Isabelle.Logics.ZF.Quotation

public meta section

open Lean Isabelle.Quotation

private def atom (x : Ident) : MacroM Lean.Term :=
  match x.getId.eraseMacroScopes with
  | `mem => `(ZF.mem)
  | `zero => `(ZF.zero)
  | `Inf => `(ZF.inf)
  | `Pow => `(ZF.pow)
  | `Union => `(ZF.union)
  | `Upair => `(ZF.upair)
  | `succ => `(ZF.succ)
  | `Subset => `(ZF.subset)
  | _ => FOL.Quotation.atom x

scoped macro:max n:num : isaExpr =>
  if n.getNat == 0 then `(isaExpr| zero) else Macro.throwUnsupported

scoped macro:50 x:isaExpr:50 " ∈ " y:isaExpr:51 : isaExpr =>
  `(isaExpr| mem $x $y)

/-- ZF uses the same object formulas as FOL, with these additional names. -/
scoped macro "isa_zf%[" k:term:max " | " p:isaExpr "]" : term => do
  Isabelle.Quotation.expand (FOL.Quotation.backend atom) (← `(isaInput| $k | $p))

end
end Silmaril.Logic.Isabelle.Logics.ZF.Quotation
