module

public import Silmaril.SSA.RepresentationHavoc.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! A new two-cell layout over Neel Krishnaswami's standard nominal heap.
Only the first cell is authoritative. The second is a private copy that may be stale. -/

@[expose] public section

namespace SSA.Ref.RepresentationHavoc.Cache

open SSA.Std
noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

abbrev Loc (Γ : Ctx sig) := Tm sig .pure Γ (.base .loc)
abbrev Value (Γ : Ctx sig) := Tm sig .pure Γ (.base .val)
abbrev result : sig.LTy := .arr (.base .val)

/-- Return the specified contents and preserve the authoritative cell. -/
def publicPost (l : Loc Γ) (v : Value Γ) : LTyR (model 𝔸) Γ result :=
  .arr _ ((pt l v).wk.and (Assn.eqTop v)) Fx.none

/-- The cache cell is owned but its contents are unspecified. -/
def layout (c : Loc Γ) : LTyR (model 𝔸) Γ result := .arr _ (ptAny c).wk Fx.none

/-- A primitive load followed by a jump with the loaded value. -/
def load (l : Loc Γ) : RTm (model 𝔸) Γ result .reg :=
  .op SEOp.read l (.exit (.var .z))

/-- The label updates the cache then passes on the original result, skipping the unit binder. -/
def refresh (c : Loc Γ) : RTm (model 𝔸) Γ result (.lab result) :=
  .lam (.op SEOp.write (.pair c.wk (.var .z)) (.exit (.var (.s .z))))

/-- Read through the public cell and refresh the private copy. -/
def cached (l c : Loc Γ) : RTm (model 𝔸) Γ result .reg :=
  .slet (refresh c) (load l)

/-- Test context. The newest variable names the cache. -/
abbrev inputs : Ctx sig := [.base .loc, .base .loc]

def data : Loc inputs := .var (.s .z)
def slot : Loc inputs := .var .z
def zero : Value inputs := .pop (SPOp.num 0) .unit

end
end SSA.Ref.RepresentationHavoc.Cache
