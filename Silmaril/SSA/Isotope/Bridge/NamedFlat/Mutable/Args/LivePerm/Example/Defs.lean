module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # Attachment reverses the register support

The signature has one fully visible request
`q : (unit + unit) × (unit + unit) → unit + unit`. There are two Boolean
registers, `a = N 7` and `b = N 8`. Every block uses the formal
`p = N 10 : unit + unit`.

```
entry:   br S0 p
S0(p):   case p x { br A p } y { br X p }         -- silent entry; X exits at once
A(p):    z := q((a, b)); br Y z                    -- visible
```

The selections are `X ↦ (b)` and `Y ↦ (a)`. The versioner's support lists
registers by their last free read: entry, then the blocks in order.
- **The source**: `A` reads `a`, then `b`. Its support without `p` is
  `[a, b]` (`regsS`).
- **The live-out table**: `A`'s exit `br Y (z, (a, ()))` reads `a` again
  after `b`. The support becomes `[b, a]` (`regs`), so the two compiler
  support positions are reversed. No register is added.

`wrongR` swaps `a` and `b` in the silent entry, the way a wrongly applied
layout permutation would:

```
S0(p):   t := (a, b); (b, a) := t; case p x { br A p } y { br X p }
```

Its layouts are the same as `permR`'s. From `p = inr ()` both leave through
`X` at once, and `X` observes `b`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LivePermExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One visible request reading two Booleans. -/
inductive QP : Type
  | q
  deriving DecidableEq

instance : HasTy QP (Ty Unit) := ⟨fun _ => .product UU UU, fun _ => UU⟩
instance : HasEff QP Bool := ⟨fun _ => true⟩

/-- The silent entry `S0`: a pure branch on `p` to `A` or to exit `X`. -/
def blockS0 : CFG.Block Reg Reg QP :=
  ⟨N 10, .term (.case (.val (.var (N 10))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 9) (.var (N 10))))⟩

/-- The wrongly permuted `S0`: `t := (a, b); (b, a) := t; case p …`. -/
def wrongBlockS0 : CFG.Block Reg Reg QP :=
  ⟨N 10, .let1 (N 12) (.val (.pair (.var (N 7)) (.var (N 8))))
    (.let2 (N 8) (N 7) (.val (.var (N 12)))
      (.term (.case (.val (.var (N 10))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 9) (.var (N 10))))))⟩

/-- `A`: `z := q((a, b)); br Y z`. -/
def blockA : CFG.Block Reg Reg QP :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 7)) (.var (N 8)))) (.term (.br (N 11) (.var (N 1))))⟩

def permR : CFG Reg Reg QP := ⟨.term (.br (N 6) (.var (N 10))), [(N 6, blockS0), (N 0, blockA)]⟩

def wrongR : CFG Reg Reg QP := ⟨.term (.br (N 6) (.var (N 10))), [(N 6, wrongBlockS0), (N 0, blockA)]⟩

/-- Two ordered exits, `X` then `Y`. -/
abbrev exits : List Reg := [N 9, N 11]

/-- Both original exits carry a Boolean. -/
abbrev exitD : Fin 2 → Ty Unit := fun _ => UU

/-- **Per-exit selections**: `X` observes `b`, `Y` observes `a`. -/
abbrev fields : Reg → List (Reg × Ty Unit) := fun k =>
  if k = N 9 then [(N 8, UU)] else if k = N 11 then [(N 7, UU)] else []

/-- **The source layout**: `a`, then `b`. -/
abbrev regsS : List (Reg × Ty Unit) := [(N 7, UU), (N 8, UU)]

/-- **The live-out table's layout**: `b`, then `a`. -/
abbrev regs : List (Reg × Ty Unit) := [(N 8, UU), (N 7, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

abbrev rank : Reg → Nat := fun _ => 0

/-- **The entry rows**: `S0`. -/
abbrev entryRows : Reg → Bool := fun ℓ => decide (ℓ = N 6)

/-- The inputs in the source layout: `p`, `a`, `b`. -/
abbrev insS : List (Reg × Ty Unit) := entryIns (N 10) UU regsS

/-- The inputs in the live-out table's layout: `p`, `b`, `a`. -/
abbrev insA : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.LivePermExample
