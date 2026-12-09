module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # A selected and an unselected register at the exit

The signature has one fully visible request
`q : (unit + unit) × ((unit + unit) × (unit + unit)) → unit + unit`. The entry argument is
`p = N 10 : unit + unit`. There are two Boolean registers: `a = N 7`, the
selected live-out, and `b = N 8`, which is not selected.

```
entry:        br A p
liveR  A(p):  y := q((p, (b, a))); a := y;         br X ()
keepR  A(p):  y := q((p, (b, a)));                 br X ()
bR     A(p):  y := q((p, (b, a))); a := y; b := y; br X ()
```

All three make the same request, which reads the entry argument and the
initial values of both registers, and leave through the same exit `X` with
the same payload `()`. So `b` and `a` are inputs of all three tables, in this
order, with or without the live-out read.
- `liveR` and `keepR` differ only in the final value of the selected `a`.
- `liveR` and `bR` differ only in the final value of the unselected `b`.

With the live-out `a` at `X`, the exposed exit type is
`unit × ((unit + unit) × unit)`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One visible request reading the entry argument, `b` and `a`. -/
inductive QL : Type
  | q
  deriving DecidableEq

instance : HasTy QL (Ty Unit) := ⟨fun _ => .product UU (.product UU UU), fun _ => UU⟩
instance : HasEff QL Bool := ⟨fun _ => true⟩

/-- `y := q((p, (b, a))); a := y; br X ()`. -/
def liveBlock : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.pair (.var (N 8)) (.var (N 7))))) (.let1 (N 7) (.val (.var (N 1)))
    (.term (.br (N 9) .unit)))⟩

/-- `y := q((p, (b, a))); br X ()`: `a` keeps its initial value. -/
def keepBlock : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.pair (.var (N 8)) (.var (N 7))))) (.term (.br (N 9) .unit))⟩

/-- `y := q((p, (b, a))); a := y; b := y; br X ()`: the unselected `b`
also changes. -/
def bBlock : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.pair (.var (N 8)) (.var (N 7))))) (.let1 (N 7) (.val (.var (N 1)))
    (.let1 (N 8) (.val (.var (N 1))) (.term (.br (N 9) .unit))))⟩

def liveR : CFG Reg Reg QL := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, liveBlock)]⟩
def keepR : CFG Reg Reg QL := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, keepBlock)]⟩
def bR : CFG Reg Reg QL := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, bBlock)]⟩

abbrev exits : List Reg := [N 9]

/-- The original exit carries `()`. -/
abbrev exitD : Fin 1 → Ty Unit := fun _ => .unit

/-- **The selection**: `a` at every exit. -/
abbrev fields : Reg → List (Reg × Ty Unit) := fun _ => [(N 7, UU)]

/-- The registers, in support order: `b`, then `a`. -/
abbrev regs : List (Reg × Ty Unit) := [(N 8, UU), (N 7, UU)]

/-- Every label takes a Boolean. -/
abbrev ptys : Reg → Ty Unit := fun _ => UU

/-- The inputs: `p`, `b`, `a`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.LiveExample
