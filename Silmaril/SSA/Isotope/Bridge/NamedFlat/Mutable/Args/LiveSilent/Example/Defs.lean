module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # A silent write before an immediate exit, with and without live-outs

The signature has one fully visible request
`q : (unit + unit) × (unit + unit) → unit + unit`. There is one Boolean
register `a = N 7`. Every block uses the formal `p = N 10 : unit + unit`, and
the entry `br S0 p` passes an external Boolean to a silent block.

```
entry:   br S0 p
S0(p):   case p x { br A p } y { br S1 p }     -- silent, rank 1
S1(p):   a := p; br X p                        -- silent, rank 0: a write, then exit X
A(p):    z := q((p, a)); br Y z                -- visible
```

On `p = inr ()` the run leaves through `X` without a request, after the
silent write `a := p`. `staleR` drops that write (`S1(p): br X p`).

Both exits carry a Boolean. The live-out selection (`fields`) lets `X`
observe the final `a`. `Y` selects nothing.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveSilentExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One visible request reading the argument and `a`. -/
inductive QL : Type
  | q
  deriving DecidableEq

instance : HasTy QL (Ty Unit) := ⟨fun _ => .product UU UU, fun _ => UU⟩
instance : HasEff QL Bool := ⟨fun _ => true⟩

/-- The silent entry block `S0`: a pure branch on `p`. -/
def blockS0 : CFG.Block Reg Reg QL :=
  ⟨N 10, .term (.case (.val (.var (N 10))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 5) (.var (N 10))))⟩

/-- The silent `S1`: `a := p; br X p`. -/
def blockS1 : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 7) (.val (.var (N 10))) (.term (.br (N 9) (.var (N 10))))⟩

/-- The stale `S1`: no write. -/
def staleBlockS1 : CFG.Block Reg Reg QL :=
  ⟨N 10, .term (.br (N 9) (.var (N 10)))⟩

/-- `A`: `z := q((p, a)); br Y z`. -/
def blockA : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 11) (.var (N 1))))⟩

def writeR : CFG Reg Reg QL :=
  ⟨.term (.br (N 6) (.var (N 10))), [(N 6, blockS0), (N 5, blockS1), (N 0, blockA)]⟩

def staleR : CFG Reg Reg QL :=
  ⟨.term (.br (N 6) (.var (N 10))), [(N 6, blockS0), (N 5, staleBlockS1), (N 0, blockA)]⟩

/-- Two ordered exits, `X` then `Y`. -/
abbrev exits : List Reg := [N 9, N 11]

/-- Both original exits carry a Boolean. -/
abbrev exitD : Fin 2 → Ty Unit := fun _ => UU

/-- **The selection**: `X` observes the final `a`, `Y` nothing. -/
abbrev fields : Reg → List (Reg × Ty Unit) := fun k => if k = N 9 then [(N 7, UU)] else []

abbrev regs : List (Reg × Ty Unit) := [(N 7, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

/-- `S0` ranks above `S1`. -/
abbrev rank : Reg → Nat := fun ℓ => if ℓ = N 6 then 1 else 0

/-- **The entry rows**: `S0` and `S1`. -/
abbrev entryRows : Reg → Bool := fun ℓ => decide (ℓ = N 6) || decide (ℓ = N 5)

/-- The inputs: `p`, then `a`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.LiveSilentExample
