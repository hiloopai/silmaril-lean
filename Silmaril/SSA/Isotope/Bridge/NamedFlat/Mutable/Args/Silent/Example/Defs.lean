module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # A register carried through two silent hops

The signature has one fully visible request
`q : (unit + unit) × (unit + unit) → unit + unit`. There is one Boolean
register `a = N 7`. Every block uses the formal `p = N 10 : unit + unit`, and
the entry `br A p` passes an external Boolean.

```
entry:        br A p
A(p):   y := q((p, a)); a := y;
        case y x { br X () } w { br S1 p }          -- visible, writes a
S1(p):  t := (p, p); (u, v) := t; br S2 u           -- silent: pure let, unpacking
S2(p):  br B p                                      -- silent: forwarding
B(p):   z := q((p, a)); br Y ()                     -- visible, reads a
```

The silent rows `S1` and `S2` have ranks 2 and 1. Every packet carries the
argument and the current `a`. `X` and `Y` are the two ordered exits.
`staleR` omits the write in `A`, so the packet forwarded through `S1` and
`S2` carries the stale `a`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One visible request reading the argument and `a`. -/
inductive QS : Type
  | q
  deriving DecidableEq

instance : HasTy QS (Ty Unit) := ⟨fun _ => .product UU UU, fun _ => UU⟩
instance : HasEff QS Bool := ⟨fun _ => true⟩

/-- `A`: `y := q((p, a)); a := y; case y …`. -/
def blockA : CFG.Block Reg Reg QS :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.let1 (N 7) (.val (.var (N 1)))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 3) (.var (N 10))))))⟩

/-- The stale `A`: no write. -/
def staleBlockA : CFG.Block Reg Reg QS :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7))))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 3) (.var (N 10)))))⟩

/-- `S1`: `t := (p, p); (u, v) := t; br S2 u`. -/
def blockS1 : CFG.Block Reg Reg QS :=
  ⟨N 10, .let1 (N 12) (.val (.pair (.var (N 10)) (.var (N 10))))
    (.let2 (N 13) (N 14) (.val (.var (N 12))) (.term (.br (N 4) (.var (N 13)))))⟩

/-- `S2`: `br B p`. -/
def blockS2 : CFG.Block Reg Reg QS := ⟨N 10, .term (.br (N 2) (.var (N 10)))⟩

/-- `B`: `z := q((p, a)); br Y ()`. -/
def blockB : CFG.Block Reg Reg QS :=
  ⟨N 10, .let1 (N 5) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 11) .unit))⟩

def silentR : CFG Reg Reg QS :=
  ⟨.term (.br (N 0) (.var (N 10))), [(N 0, blockA), (N 3, blockS1), (N 4, blockS2), (N 2, blockB)]⟩

def staleR : CFG Reg Reg QS :=
  ⟨.term (.br (N 0) (.var (N 10))), [(N 0, staleBlockA), (N 3, blockS1), (N 4, blockS2), (N 2, blockB)]⟩

/-- Two ordered exits, `X` then `Y`. -/
abbrev exits : List Reg := [N 9, N 11]

abbrev exitD : Fin 2 → Ty Unit := fun _ => .unit

abbrev regs : List (Reg × Ty Unit) := [(N 7, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

/-- **The termination certificate**: `S1` above `S2`. -/
abbrev rank : Reg → Nat := fun ℓ => if ℓ = N 3 then 2 else if ℓ = N 4 then 1 else 0

/-- The inputs: `p`, then `a`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.SilentExample
