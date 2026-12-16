module

public import Silmaril.SSA.LockAnnotations.Table.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.LeTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolThr.Thms
public import Silmaril.SSA.Krishnaswami599.Conc.EraseLayers.Thms

/-! Neel Krishnaswami's two-cell counterexample to R1 in
*ssa-v2*, concurrent/equations.md §4.16. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.LockAnnotations

open Ref _root_.SSA.Std
open scoped ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Two locations and a shared value, newest variable first. -/
abbrev inputs : Ctx sigD16 := [.base .val, .base .loc, .base .loc]

/-- `false` chooses the first location, `true` the second. -/
def deposit (side : Bool) : FmlInD16 (thrD16 A) inputs :=
  (BodyInD16.pt (.var (if side then .s .z else .s (.s .z))) (.var .z)).fml 0

/-- Both cells are owned separately. -/
def entry : CAssnD16 (thrD16 A) inputs :=
  (deposit false).assn.star (deposit true).assn

/-- The returned lock guards one cell. The caller still owns the other. -/
def branch (side : Bool) : CAssnD16 (thrD16 A) (.base .lck :: inputs) :=
  (lockAD16 1 one_pos (le_refl _) (.var .z) (deposit side).wk).star
    (deposit (!side)).assn.wk

/-- A single exit type admits either allocation of ownership. -/
def target : LTyRD16 (thrD16 A).parts inputs (.arr (.base .lck)) :=
  .arr _ ((branch false).or (branch true)) Fx.one

/-- Create the lock and return its key. Only the annotation varies. -/
def program (side : Bool) :
    CTm9BA (thrD16 A) inputs (Comp.all9BA _) (.arr (.base .lck)) .reg :=
  .newlock (deposit side) (.app .stoup (.var .z))

end
end SSA.LockAnnotations
