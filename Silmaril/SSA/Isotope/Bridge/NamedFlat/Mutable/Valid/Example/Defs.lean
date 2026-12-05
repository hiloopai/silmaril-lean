module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example.Defs

/-! # A Boolean writable register: a write before a backedge

The signature is #8140's `query : unit + unit → unit + unit`, fully visible.
The register `r = N 7 : unit + unit` is written by the program and read as
the request operand. The ordered exits are `[N 8, N 9]`.

`loopR`, one block `A = N 0` with parameter `p = N 10`:

```
y := query(r); r := y;
case y x { br N9 () } z { br A () }
```

The reply `inl` leaves through the second ordered exit. The reply `inr` is
written to `r` and the loop goes back, so the next request asks
`query(inr ())`.

`staleR`, the variant without the write: `y := query(r); case y { … }`.
Every request asks with the initial value of `r`.

**What versioning produces** (`loopG`, `staleG`, checked against the
compiler in the proof module).
- The entry packs the initial store value of `r` (capture `0`):
  `br A ((), (r₀, ()))`.
- Row `A` takes the packet `p : unit × (unit + unit) × unit` and unpacks it
  with `let (u, q) := p; let (t, w) := q`. It requests `query(t)`, at the
  current version of `r`.
- In `loopG`, `r' := y` is the single new version, and it is the value
  carried on the backedge `br A ((), (r', ()))`. The exit is label `2`, the
  second ordered exit `N 9`.
- In `staleG`, the backedge carries `t`, the unchanged version.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RegisterExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

/-- Block `A`: `y := query(r); r := y; case y x { br N9 () } z { br A () }`. -/
def loopBlock : CFG.Block Reg Reg QOp :=
  ⟨N 10, .let1 (N 1) (.app .query (.var (N 7))) (.let1 (N 7) (.val (.var (N 1)))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit))))⟩

def loopR : CFG Reg Reg QOp := ⟨.term (.br (N 0) .unit), [(N 0, loopBlock)]⟩

/-- The variant without the write. -/
def staleBlock : CFG.Block Reg Reg QOp :=
  ⟨N 10, .let1 (N 1) (.app .query (.var (N 7)))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit)))⟩

def staleR : CFG Reg Reg QOp := ⟨.term (.br (N 0) .unit), [(N 0, staleBlock)]⟩

abbrev exits : List Reg := [N 8, N 9]

/-- The register is the single input name. -/
abbrev names : Fin 1 → Reg := fun _ => N 7

/-- The versioned elaboration of `loopR`. -/
def loopG : LambdaSSA.FiniteCFG QOp 1 2 1 :=
  ⟨.br 0 (.pair .unit (.pair (.bv 0) .unit)), fun _ =>
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .query (.bv 1)) (.let₁ (.bv 0)
      (.case (.bv 1) (.br 2 .unit) (.br 0 (.pair .unit (.pair (.bv 1) .unit)))))))⟩

/-- The versioned elaboration of `staleR`. -/
def staleG : LambdaSSA.FiniteCFG QOp 1 2 1 :=
  ⟨.br 0 (.pair .unit (.pair (.bv 0) .unit)), fun _ =>
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .query (.bv 1))
      (.case (.bv 0) (.br 2 .unit) (.br 0 (.pair .unit (.pair (.bv 3) .unit))))))⟩

end Silmaril.Isotope.Bridge.NamedFlat.RegisterExample
