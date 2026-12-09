module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # Ordered request labels with carried state

The signature has three fully visible requests, all of type
`(unit + unit) × (unit + unit) → unit + unit`: `lo`, `hi` and `q`. The
primitive order is `lo ≤ hi` (and every label below itself). There is one
Boolean register `a = N 7` and the formal `p = N 10`.

```
loR   A(p):  z := lo((p, a)); a := z; br B p      -- the reply is carried in a
      B(p):  w := q((p, a)); br X w               -- the next request reads it
hiR   A(p):  z := hi((p, a)); a := z; br B p
```

- `loR` natively refines `hiR`, but not conversely.
- `opR` differs from `loR` only in `A`'s operand, `lo((a, p))`. It is
  rejected against `hiR`: a changed register operand is not a refinement.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- Three visible requests. -/
inductive QR : Type
  | lo
  | hi
  | q
  deriving DecidableEq

instance : HasTy QR (Ty Unit) := ⟨fun _ => .product UU UU, fun _ => UU⟩
instance : HasEff QR Bool := ⟨fun _ => true⟩

/-- **The primitive order**: `lo ≤ hi`, and reflexivity. -/
def le : QR → QR → Bool := fun f g => decide (f = g) || (decide (f = .lo) && decide (g = .hi))

/-- `A` with request label `f` and operand `(x, y)`. -/
def blockA (f : QR) (x y : Reg) : CFG.Block Reg Reg QR :=
  ⟨N 10, .let1 (N 1) (.app f (.pair (.var x) (.var y))) (.let1 (N 7) (.val (.var (N 1))) (.term (.br (N 2) (.var (N 10)))))⟩

/-- `B`: `w := q((p, a)); br X w`. -/
def blockB : CFG.Block Reg Reg QR :=
  ⟨N 10, .let1 (N 3) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 9) (.var (N 3))))⟩

def table (f : QR) (x y : Reg) : CFG Reg Reg QR :=
  ⟨.term (.br (N 0) (.var (N 10))), [(N 0, blockA f x y), (N 2, blockB)]⟩

/-- The refining table: `lo((p, a))`. -/
abbrev loR : CFG Reg Reg QR := table .lo (N 10) (N 7)

/-- The refined table: `hi((p, a))`. -/
abbrev hiR : CFG Reg Reg QR := table .hi (N 10) (N 7)

/-- The changed operand: `lo((a, p))`. -/
abbrev opR : CFG Reg Reg QR := table .lo (N 7) (N 10)

abbrev exits : List Reg := [N 9]

abbrev exitD : Fin 1 → Ty Unit := fun _ => UU

abbrev regs : List (Reg × Ty Unit) := [(N 7, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

/-- The inputs: `p`, then `a`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
