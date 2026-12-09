module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # A silent entry that may exit immediately

The signature has one fully visible request
`q : (unit + unit) × (unit + unit) → unit + unit`. There is one Boolean
register `a = N 7`. Every block uses the formal `p = N 10 : unit + unit`, and
the entry `br S0 p` passes an external Boolean to a silent block. Both
ordered exits `X = N 9` and `Y = N 11` carry a Boolean.

```
entry:   br S0 p
S0(p):   t := (p, p); (u, w) := t; a := u;          -- silent
         case w x { br A p } y { br X w }           -- the Boolean picks A or exit X
A(p):    z := q((p, a)); br Y z                      -- visible
```

On `p = inl ()` the run reaches the visible `A`. On `p = inr ()` it leaves at
once through `X` with payload `w = inr ()`, with no request.

The variants differ only in that exit:
- `labelR` exits through `Y` instead of `X`, with the same payload;
- `payloadR` exits through `X` with the constant `c := inl ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentExitExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One visible request reading the argument and `a`. -/
inductive QX : Type
  | q
  deriving DecidableEq

instance : HasTy QX (Ty Unit) := ⟨fun _ => .product UU UU, fun _ => UU⟩
instance : HasEff QX Bool := ⟨fun _ => true⟩

/-- The silent entry block `S0`, branching to `A` or to exit `X`. -/
def blockS0 : CFG.Block Reg Reg QX :=
  ⟨N 10, .let1 (N 12) (.val (.pair (.var (N 10)) (.var (N 10))))
    (.let2 (N 13) (N 14) (.val (.var (N 12))) (.let1 (N 7) (.val (.var (N 13)))
      (.term (.case (.val (.var (N 14))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 9) (.var (N 14)))))))⟩

/-- `S0` exiting through `Y` instead. -/
def labelBlockS0 : CFG.Block Reg Reg QX :=
  ⟨N 10, .let1 (N 12) (.val (.pair (.var (N 10)) (.var (N 10))))
    (.let2 (N 13) (N 14) (.val (.var (N 12))) (.let1 (N 7) (.val (.var (N 13)))
      (.term (.case (.val (.var (N 14))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 11) (.var (N 14)))))))⟩

/-- `S0` exiting through `X` with the constant `c := inl ()`. -/
def payloadBlockS0 : CFG.Block Reg Reg QX :=
  ⟨N 10, .let1 (N 12) (.val (.pair (.var (N 10)) (.var (N 10))))
    (.let2 (N 13) (N 14) (.val (.var (N 12))) (.let1 (N 7) (.val (.var (N 13)))
      (.let1 (N 15) (.inl .unit)
        (.term (.case (.val (.var (N 14))) (N 20) (.br (N 0) (.var (N 10))) (N 21) (.br (N 9) (.var (N 15))))))))⟩

/-- `A`: `z := q((p, a)); br Y z`. -/
def blockA : CFG.Block Reg Reg QX :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 11) (.var (N 1))))⟩

def exitR : CFG Reg Reg QX :=
  ⟨.term (.br (N 6) (.var (N 10))), [(N 6, blockS0), (N 0, blockA)]⟩

def labelR : CFG Reg Reg QX :=
  ⟨.term (.br (N 6) (.var (N 10))), [(N 6, labelBlockS0), (N 0, blockA)]⟩

def payloadR : CFG Reg Reg QX :=
  ⟨.term (.br (N 6) (.var (N 10))), [(N 6, payloadBlockS0), (N 0, blockA)]⟩

/-- Two ordered exits, `X` then `Y`. -/
abbrev exits : List Reg := [N 9, N 11]

/-- Both exits carry a Boolean. -/
abbrev exitD : Fin 2 → Ty Unit := fun _ => UU

abbrev regs : List (Reg × Ty Unit) := [(N 7, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

/-- The annotation of the constant `c = N 15`. -/
abbrev annC : Reg → Option (Ty Unit) := fun x => if x = N 15 then some UU else none

/-- No silent block jumps to a silent block, so one rank suffices. -/
abbrev rank : Reg → Nat := fun _ => 0

/-- **The entry rows**: `S0`. -/
abbrev entryRows : Reg → Bool := fun ℓ => decide (ℓ = N 6)

/-- The inputs: `p`, then `a`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

end Silmaril.Isotope.Bridge.NamedFlat.SilentExitExample
