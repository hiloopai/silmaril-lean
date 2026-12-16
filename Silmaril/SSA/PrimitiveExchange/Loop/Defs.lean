module

public import Silmaril.SSA.PrimitiveExchange.Defs

/-! An action-only loop in Neel Krishnaswami's sequential refined syntax. -/

@[expose] public section

namespace SSA.PrimitiveExchange

open Ref
noncomputable section

abbrev U : sig.LTy := .arr .unit
abbrev Prefix := RTm model [] U .reg

/-- The left branch exits. The right branch jumps back to the loop header. -/
def round : RTm model [] (.prod U U) (.lab U) :=
  .lam (.op (Op.cmd .tick) .unit (.case (.var .z)
    (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)))

def loop : Prefix := .app (.fix .stoup round) .unit

/-- Commit to a positive, finite balance. The result bit is ignored. -/
def commit : Prefix := .op (Op.cmd .seal) .unit (.exit .unit)

/-- The common continuation ignores the two unit arguments. -/
def done : RTm model [.unit, .unit] U .reg := .exit .unit

def before : Prefix := .slet (.lam (.slet (.lam done) commit.wk)) loop
def after : Prefix := .slet (.lam (.slet (.lam (done.ren Ren.swap)) loop.wk)) commit

def exits : LTyR model [] U := .arr .unit .top Fx.one
def inputs : Assn model [] := (Assn.top.star .top).star .emp

end
end SSA.PrimitiveExchange
