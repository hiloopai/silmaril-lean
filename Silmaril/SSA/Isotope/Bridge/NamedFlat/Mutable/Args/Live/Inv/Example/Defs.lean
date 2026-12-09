module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Example.Defs

/-! # Two exits with different selections, and a rebound register

The signature and the entry argument `p : unit + unit` are those of
`Live/Example`. The request is `q((p, (a, b)))`, so the register support is
`a`, then `b`, both in the source and in the live-out tables. There are two exits:
- `X = N 9` selects `a`;
- `Y = N 11` selects `b`.

```
multiR  A(p):  y := q((p, (a, b))); a := y;
               case y x { br X () } w { br Y () }
wrongR  A(p):  y := q((p, (a, b))); a := (); br X ()
okR     A(p):  y := q((p, (a, b))); a := (); br Y ()
```

`wrongR` and `okR` rebind the selected register `a` to `()`. Before `X`,
which observes `a`, that is wrong. Before `Y`, which observes only `b`, it is
irrelevant.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveInvExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LiveExample (Reg QL)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- `y := q((p, (a, b))); a := y; case y …`: two exits. -/
def multiBlock : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.pair (.var (N 7)) (.var (N 8)))))
    (.let1 (N 7) (.val (.var (N 1)))
      (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 11) .unit))))⟩

/-- `y := q((p, (a, b))); a := (); br X ()`: `a` is a `unit` at `X`. -/
def wrongBlock : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.pair (.var (N 7)) (.var (N 8)))))
    (.let1 (N 7) (.val .unit) (.term (.br (N 9) .unit)))⟩

/-- `y := q((p, (a, b))); a := (); br Y ()`: `Y` does not observe `a`. -/
def okBlock : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 1) (.app .q (.pair (.var (N 10)) (.pair (.var (N 7)) (.var (N 8)))))
    (.let1 (N 7) (.val .unit) (.term (.br (N 11) .unit)))⟩

def multiR : CFG Reg Reg QL := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, multiBlock)]⟩
def wrongR : CFG Reg Reg QL := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, wrongBlock)]⟩
def okR : CFG Reg Reg QL := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, okBlock)]⟩

/-- Two ordered exits, `X` then `Y`. -/
abbrev exits : List Reg := [N 9, N 11]

/-- Both original exits carry `()`. -/
abbrev exitD : Fin 2 → Ty Unit := fun _ => .unit

/-- **Per-exit selections**: `X` selects `a`, `Y` selects `b`. -/
abbrev fields : Reg → List (Reg × Ty Unit) := fun k =>
  if k = N 9 then [(N 7, UU)] else if k = N 11 then [(N 8, UU)] else []

/-- The registers, in support order: `a`, then `b`. -/
abbrev regs : List (Reg × Ty Unit) := [(N 7, UU), (N 8, UU)]

abbrev ptys : Reg → Ty Unit := fun _ => UU

end Silmaril.Isotope.Bridge.NamedFlat.LiveInvExample
