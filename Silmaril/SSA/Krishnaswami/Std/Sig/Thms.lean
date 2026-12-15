module

public import Silmaril.SSA.Krishnaswami.Model.Heap.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Sig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: its signature and its types (notes/concurrent/model.md 5.2)

* `Std.SBase`: the base types `Loc`, `Val`, `Tid`, `Lock`.
* `Std.SPOp`: the pure instructions.  `num n : 1 → Val` and `ptr : Loc → Val`.
* `Std.SEOp`: the actions `read`, `write`, `alloc`, `free`, and the choice of a scheduler.
* `Std.sig`: the signature.
* `Std.base 𝔸`: the set of each base type.  A location, a thread id and a lock are names; a value is
  a number or a name (`Val 𝔸`, `Model/Heap.lean`).
* `Std.pop`: the meaning of the pure instructions, which is equivariant.
-/

@[expose] public section

namespace SSA

open Nom

namespace Std

/-- The base types. -/
inductive SBase
  /-- locations -/
  | loc
  /-- the values that a heap stores -/
  | val
  /-- thread ids -/
  | tid
  /-- locks -/
  | lck

/-- The pure instructions. -/
inductive SPOp
  /-- the number `n`, as a value -/
  | num (n : ℕ)
  /-- a location, as a value -/
  | ptr

/-- The actions. -/
inductive SEOp
  | read
  | write
  | alloc
  | free
  /-- the choice of a scheduler -/
  | ch

/-- The standard signature. -/
@[reducible]
def sig : Sig where
  Base := SBase
  POp := SPOp
  EOp := SEOp
  psrc
    | .num _ => .unit
    | .ptr => .base .loc
  ptrg _ := .base .val
  esrc
    | .read => .base .loc
    | .write => .prod (.base .loc) (.base .val)
    | .alloc => .base .val
    | .free => .base .loc
    | .ch => .unit
  etrg
    | .read => .base .val
    | .write => .unit
    | .alloc => .base .loc
    | .free => .unit
    | .ch => .sum .unit .unit

/-- The set of each base type. -/
@[reducible]
def base (𝔸 : Type) : SBase → Type
  | .loc => 𝔸
  | .val => Val 𝔸
  | .tid => 𝔸
  | .lck => 𝔸

variable {𝔸 : Type} [DecidableEq 𝔸]

@[reducible] instance base.nominal (b : SBase) : Nominal 𝔸 (base 𝔸 b) :=
  match b with
  | .loc => inferInstanceAs (Nominal 𝔸 𝔸)
  | .val => inferInstanceAs (Nominal 𝔸 (Val 𝔸))
  | .tid => inferInstanceAs (Nominal 𝔸 𝔸)
  | .lck => inferInstanceAs (Nominal 𝔸 𝔸)

/-- The meaning of the pure instructions. -/
def pop : (p : SPOp) → Ref.TyDen (base 𝔸) (sig.psrc p) → Ref.TyDen (base 𝔸) (sig.ptrg p)
  | .num n, _ => Val.num n
  | .ptr, l => Val.name l

theorem pop_smul [Infinite 𝔸] (p : SPOp) (π : FinPerm 𝔸)
    (a : Ref.TyDen (base 𝔸) (sig.psrc p)) : pop p (π • a) = π • pop p a := by
  cases p <;> rfl

end Std

end SSA
