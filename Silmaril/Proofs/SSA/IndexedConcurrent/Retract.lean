module

public import Silmaril.SSA.IndexedConcurrent.Defs
public import Silmaril.SSA.IndexedKrishnaswami.Retract

/-!
# Exact retraction of annotated control
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

theorem expand_quote_r (d : Dialect) {Γ : Ctx S} {l : S.LTy} {p : S.CTy}
    (t : RTm I Γ l p) : (RControl.quote d t).expand = t := by
  induction t <;> simp only [RControl.quote, RControl.expand, Expr.expand_quote, *]
  case fst x hx => exact congrArg RTm.fst hx
  case snd x hx => exact congrArg RTm.snd hx
  case pair x y hx hy => exact congrArg₂ RTm.pair hx hy
  case «case» v x y hx hy =>
    change RTm.case (Expr.quote d v).expand (RControl.quote d x).expand (RControl.quote d y).expand = _
    rw [Expr.expand_quote, hx, hy]
  case abort v => exact congrArg RTm.abort (Expr.expand_quote d v)
  rfl

theorem expand_quote_c (d : Dialect) {Γ : Ctx S} {l : S.LTy} {p : S.CTy}
    (t : CTm T Γ l p) : (CControl.quote d t).expand = t := by
  induction t <;> simp only [CControl.quote, CControl.expand, Expr.expand_quote, *]
  case fst x hx => exact congrArg CTm.fst hx
  case snd x hx => exact congrArg CTm.snd hx
  case pair x y hx hy => exact congrArg₂ CTm.pair hx hy
  case «case» v x y hx hy =>
    change CTm.case (Expr.quote d v).expand (CControl.quote d x).expand (CControl.quote d y).expand = _
    rw [Expr.expand_quote, hx, hy]
  case abort v => exact congrArg CTm.abort (Expr.expand_quote d v)
  rfl

end Silmaril.Proofs.SSA.IndexedConcurrent
