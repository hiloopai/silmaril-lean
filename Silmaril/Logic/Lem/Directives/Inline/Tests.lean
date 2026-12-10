module

import Silmaril.Logic.Lem.Directives.Inline.Transfer

/-! # Partial, saturated and higher-order inline applications -/

namespace Silmaril.Logic.Lem.Directives.Inline.Tests
open Core

abbrev constScheme : Scheme := ⟨2, .arr (.param 0) (.arr (.param 1) (.param 0))⟩

inductive Symbol : Scheme → Type
  | keep : Symbol constScheme

abbrev extra : Fragment := ⟨Symbol⟩
variable {F : Fragment} {n d : Nat} {Γ : Ctx n d}

def defs : Definitions F extra
  | _, .keep => .lam (.lam (.var 1))

def keep (a b : Ty n) : Term (F.sum extra) Γ (.arr a (.arr b a)) :=
  .global ⟨constScheme, Sum.inr Symbol.keep, Fin.cases a (fun _ => b)⟩

/-- The argument refers to the outer Boolean. The residual lambda also
binds a Boolean, so type checking alone would miss variable capture. -/
def capture : Term (F.sum extra) (Fin.elim0 : Ctx 0 0) (.arr .bool (.arr .bool .bool)) :=
  .lam (.app (keep .bool .bool) (.var 0))

example : (expand (definitions defs) (capture (F := F))).erase =
    .lam .bool (.lam .bool (.var 1)) := rfl

/-- Oversaturation applies the returned function. -/
def over : Term (F.sum extra) (Fin.elim0 : Ctx 0 0) .bool :=
  .app (.app (.app (keep (.arr .bool .bool) .bool) (.lam (.var 0))) (.bool false)) (.bool true)

example : (expand (definitions defs) (over (F := F))).erase = .bool true := rfl

/-- The same signature and a well-typed replacement do not imply agreement.
This proposed implementation returns the default point. -/
def wrong {T : TypeModel} (M : Model F) : Model (F.sum extra) :=
  M.sum (fun s _ δ => (s.body.denote δ).point)

example {T : TypeModel} (M : Model F) : ¬ Represents (definitions (n := 0) defs) (wrong M) M := by
  intro h
  have e := eval_expand _ Fin.elim0 h capture (fun i => i.elim0)
  exact Bool.noConfusion (congrFun (congrFun e true) false)

end Silmaril.Logic.Lem.Directives.Inline.Tests
