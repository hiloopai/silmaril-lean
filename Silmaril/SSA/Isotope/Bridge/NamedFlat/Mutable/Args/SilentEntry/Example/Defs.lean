module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # Starting silently

The signature has one fully visible request
`q : (unit + unit) × (unit + unit) → unit + unit`. There is one Boolean
register `a = N 7`. Every block uses the formal `p = N 10 : unit + unit`, and
the entry `br S0 p` passes an external Boolean to a silent block.

```
entry:   br S0 p
S0(p):   t := (p, p); (u, w) := t; a := u;          -- silent: pure unpacking, a write
         case w x { br A p } y { br B p }           --         and a pure branch
A(p):    z := q((p, a)); br X ()                     -- visible
B(p):    z := q((p, a)); br Y ()                     -- visible
```

The first request reads the external argument and the register value set by
the silent prefix. `staleR` omits the write `a := u`, so its first request
reads the initial `a`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentEntryExample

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

/-- The silent entry block `S0`. -/
def blockS0 : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 12) (.val (.pair (.var (N 10)) (.var (N 10))))
    (.let2 (N 13) (N 14) (.val (.var (N 12))) (.let1 (N 7) (.val (.var (N 13)))
      (.term (.case (.val (.var (N 14))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 2) (.var (N 10)))))))⟩

/-- The stale `S0`: no write. -/
def staleBlockS0 : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 12) (.val (.pair (.var (N 10)) (.var (N 10))))
    (.let2 (N 13) (N 14) (.val (.var (N 12)))
      (.term (.case (.val (.var (N 14))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 2) (.var (N 10))))))⟩

/-- `A`: `z := q((p, a)); br X ()`. -/
def blockA : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 9) .unit))⟩

/-- `B`: `z := q((p, a)); br Y ()`. -/
def blockB : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 11) .unit))⟩

def entryR : CFG Reg Reg QE :=
  ⟨.term (.br (N 6) (.var (N 10))), [(N 6, blockS0), (N 0, blockA), (N 2, blockB)]⟩

def staleR : CFG Reg Reg QE :=
  ⟨.term (.br (N 6) (.var (N 10))), [(N 6, staleBlockS0), (N 0, blockA), (N 2, blockB)]⟩

/-- Two ordered exits, `X` then `Y`. -/
abbrev exits : List Reg := [N 9, N 11]

abbrev exitD : Fin 2 → Ty Unit := fun _ => .unit

abbrev regs : List (Reg × Ty Unit) := [(N 7, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

/-- No silent block jumps to a silent block, so one rank suffices. -/
abbrev rank : Reg → Nat := fun _ => 0

/-- **The entry rows**: `S0`. -/
abbrev entryRows : Reg → Bool := fun ℓ => decide (ℓ = N 6)

/-- The inputs: `p`, then `a`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.SilentEntryExample
