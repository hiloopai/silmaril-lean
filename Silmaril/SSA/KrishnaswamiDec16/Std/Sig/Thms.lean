module

public import Silmaril.SSA.Krishnaswami.Std.Sig.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Sig.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Std

/-- The actions. -/
inductive SEOpD16
  | read
  | write
  | alloc
  | free
  /-- `flip : 1 → 1 + 1`, the action of choice (notes/concurrent/ghost.md) -/
  | flip

/-- The standard signature. -/
@[reducible]
def sigD16 : Sig where
  Base := SBase
  POp := SPOp
  EOp := SEOpD16
  psrc
    | .num _ => .unit
    | .ptr => .base .loc
  ptrg _ := .base .val
  esrc
    | .read => .base .loc
    | .write => .prod (.base .loc) (.base .val)
    | .alloc => .base .val
    | .free => .base .loc
    | .flip => .unit
  etrg
    | .read => .base .val
    | .write => .unit
    | .alloc => .base .loc
    | .free => .unit
    | .flip => .sum .unit .unit

variable {𝔸 : Type} [DecidableEq 𝔸]

/-- The meaning of the pure instructions. -/
def popD16 : (p : SPOp) → Ref.TyDen (base 𝔸) (sigD16.psrc p) → Ref.TyDen (base 𝔸) (sigD16.ptrg p)
  | .num n, _ => Val.num n
  | .ptr, l => Val.name l

theorem pop_smulD16 [Infinite 𝔸] (p : SPOp) (π : FinPerm 𝔸)
    (a : Ref.TyDen (base 𝔸) (sigD16.psrc p)) : popD16 p (π • a) = π • popD16 p a := by
  cases p <;> rfl

end Std

end SSA
