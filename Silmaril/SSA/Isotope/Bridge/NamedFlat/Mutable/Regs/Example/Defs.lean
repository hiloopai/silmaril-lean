module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # Two Boolean registers: one updated, one preserved, both observed

The signature has one fully visible request,
`query : (unit + unit) × (unit + unit) → unit + unit`. Its operand is the
pair of both registers, so every request observes both.

The registers are `a = N 7` and `b = N 8`, both Booleans, in that layout
order. `twoR` has one block `A = N 0`, with parameter `N 10`:

```
y := query((a, b)); a := y;
case y x { br N9 () } z { br A () }
```

The reply `inl` leaves through the second ordered exit. The reply `inr` is
written to `a` and the loop goes back, so the backedge carries the new `a`
and the unchanged `b`. `staleTwoR` omits the write.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.TwoRegExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- One visible request reading both registers. -/
inductive Q2 : Type
  | query
  deriving DecidableEq

instance : HasTy Q2 (Ty Unit) := ⟨fun _ => .product (.coprod .unit .unit) (.coprod .unit .unit),
  fun _ => .coprod .unit .unit⟩
instance : HasEff Q2 Bool := ⟨fun _ => true⟩

/-- Block `A`: `y := query((a, b)); a := y; case y …`. -/
def twoBlock : CFG.Block Reg Reg Q2 :=
  ⟨N 10, .let1 (N 1) (.app .query (.pair (.var (N 7)) (.var (N 8)))) (.let1 (N 7) (.val (.var (N 1)))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit))))⟩

def twoR : CFG Reg Reg Q2 := ⟨.term (.br (N 0) .unit), [(N 0, twoBlock)]⟩

/-- The variant without the write. -/
def staleTwoBlock : CFG.Block Reg Reg Q2 :=
  ⟨N 10, .let1 (N 1) (.app .query (.pair (.var (N 7)) (.var (N 8))))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit)))⟩

def staleTwoR : CFG Reg Reg Q2 := ⟨.term (.br (N 0) .unit), [(N 0, staleTwoBlock)]⟩

abbrev exits : List Reg := [N 8, N 9]

/-- Both exits carry `()`. -/
abbrev exitD : Fin 2 → Ty Unit := fun _ => .unit

/-- The register layout: `a = N 7`, then `b = N 8`, both Booleans. -/
abbrev regs : List (Reg × Ty Unit) := [(N 7, UU), (N 8, UU)]

/-- The versioned elaboration of `twoR`. The entry packs `(a₀, b₀)`. The row
unpacks `p`, then `a`, then `b`, and requests `query((a, b))`. The backedge
carries `((), (a', (b, ())))`: the written `a'` and the unchanged `b`. -/
def twoG : LambdaSSA.FiniteCFG Q2 1 2 2 :=
  ⟨.br 0 (.pair .unit (.pair (.bv 0) (.pair (.bv 1) .unit))), fun _ =>
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .query (.pair (.bv 3) (.bv 1))) (.let₁ (.bv 0)
      (.case (.bv 1) (.br 2 .unit) (.br 0 (.pair .unit (.pair (.bv 1) (.pair (.bv 4) .unit)))))))))⟩

/-- The versioned elaboration of `staleTwoR`: the backedge carries `(a, b)`. -/
def staleTwoG : LambdaSSA.FiniteCFG Q2 1 2 2 :=
  ⟨.br 0 (.pair .unit (.pair (.bv 0) (.pair (.bv 1) .unit))), fun _ =>
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .query (.pair (.bv 3) (.bv 1)))
      (.case (.bv 0) (.br 2 .unit) (.br 0 (.pair .unit (.pair (.bv 5) (.pair (.bv 3) .unit))))))))⟩

end Silmaril.Isotope.Bridge.NamedFlat.TwoRegExample
