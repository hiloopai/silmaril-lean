module

public import Silmaril.SSA.RestrictiveExits.Sequential.Thms

/-! A standard SSA action passing its result to a block. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
variable {S : Sig} {Γ : Ctx S} {A : S.Ty} {l : S.LTy}

/-- Invoke a block in the original context on the instruction result. -/
def pass (t : Lbl S Γ l (.arr A)) : Reg S (A :: Γ) l := .app t.wk (.var .z)

namespace Reserved

abbrev ctx : Ctx sig := [.base .loc]
abbrev ret : sig.LTy := .arr (.base .loc)
abbrev zero : Tm sig .pure ctx (.base .val) := Tm.pop (S := sig) (.num 0) .unit

/-- The returned key is fresh for the input location and owns a singleton. -/
def freshCell : Assn (model ℕ) (.base .loc :: ctx) :=
  (pt (.var .z) (Tm.pop (S := sig) (.num 0) .unit)).and .fresh

def exit : LTyR (model ℕ) ctx ret := .arr _ freshCell .one

def jump : Reg sig (.base .loc :: ctx) ret := .app .stoup (.var .z)

def direct : Reg sig ctx ret := .op .alloc zero jump

def routed : Reg sig ctx ret := .op .alloc zero (call jump)

/-- The actual ordinary action post at empty frame. -/
def raw : Assn (model ℕ) (.base .loc :: ctx) :=
  (((specs ℕ).sp .alloc).postAt zero .unit).star (Assn.emp (I := model ℕ) (Γ := ctx)).wk

end Reserved
end Silmaril.SSA.RestrictiveExits.Sequential
