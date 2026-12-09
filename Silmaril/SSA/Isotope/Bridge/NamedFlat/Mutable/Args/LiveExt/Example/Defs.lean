module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveExt.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # A selected register that the source never mentions

The signature has one fully visible request
`q : (unit + unit) × (unit + unit) → unit + unit`. The source has one Boolean
register `a = N 7`. Every block uses the formal `p = N 10 : unit + unit`.

```
entry:   br S0 p
S0(p):   case p x { br A p } y { br X p }      -- silent entry; X exits at once
A(p):    z := q((p, a)); br Y z                 -- visible
```

The selections are `X ↦ (c)` and `Y ↦ (a, c)`, where `c = N 8` is a
**new register**: a Boolean that the source never reads, writes or binds.
- The source's support is `[a]` (`regsS`).
- The live-out table reads `c` at both exits, so its support grows to
  `[a, c]` (`regs`). `c` gets its own initial input slot.

`writeR` differs only in `A`, which writes the reply into `a` before the
exit: `z := q((p, a)); a := z; br Y z`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveExtExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One visible request reading the argument and `a`. -/
inductive QE : Type
  | q
  deriving DecidableEq

instance : HasTy QE (Ty Unit) := ⟨fun _ => .product UU UU, fun _ => UU⟩
instance : HasEff QE Bool := ⟨fun _ => true⟩

/-- The silent entry `S0`. -/
def blockS0 : CFG.Block Reg Reg QE :=
  ⟨N 10, .term (.case (.val (.var (N 10))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 9) (.var (N 10))))⟩

/-- `A`: `z := q((p, a)); br Y z`. -/
def blockA : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 11) (.var (N 1))))⟩

/-- `A` with the write: `z := q((p, a)); a := z; br Y z`. -/
def writeBlockA : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7))))
    (.let1 (N 7) (.val (.var (N 1))) (.term (.br (N 11) (.var (N 1)))))⟩

def extR : CFG Reg Reg QE := ⟨.term (.br (N 6) (.var (N 10))), [(N 6, blockS0), (N 0, blockA)]⟩

def writeR : CFG Reg Reg QE := ⟨.term (.br (N 6) (.var (N 10))), [(N 6, blockS0), (N 0, writeBlockA)]⟩

/-- Two ordered exits, `X` then `Y`. -/
abbrev exits : List Reg := [N 9, N 11]

/-- Both original exits carry a Boolean. -/
abbrev exitD : Fin 2 → Ty Unit := fun _ => UU

/-- **Per-exit selections**: `X` observes the new `c`, `Y` observes `a` and
`c`. -/
abbrev fields : Reg → List (Reg × Ty Unit) := fun k =>
  if k = N 9 then [(N 8, UU)] else if k = N 11 then [(N 7, UU), (N 8, UU)] else []

/-- **The source layout**: `a`. -/
abbrev regsS : List (Reg × Ty Unit) := [(N 7, UU)]

/-- **The new register**: `c : unit + unit`. -/
abbrev extra : List (Reg × Ty Unit) := [(N 8, UU)]

/-- **The live-out table's layout**: `a`, then `c`. -/
abbrev regs : List (Reg × Ty Unit) := [(N 7, UU), (N 8, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

abbrev rank : Reg → Nat := fun _ => 0

/-- **The entry rows**: `S0`. -/
abbrev entryRows : Reg → Bool := fun ℓ => decide (ℓ = N 6)

/-- The inputs of the live-out table: `p`, `a`, `c`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.LiveExtExample
