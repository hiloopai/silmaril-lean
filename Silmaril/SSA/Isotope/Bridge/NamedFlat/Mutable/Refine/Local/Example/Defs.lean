module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Defs

/-! # A repeated identical request with distinguishable replies

This reuses #8415's signature and order. Both tables make the same request
`q((p, p))` twice, with the same operand. They differ only in which reply
they return:

```
firstR  A(p):  z := q((p, p)); a := z; br B p
        B(p):  w := q((p, p)); u := (a, w); br X a     -- the first reply
lastR   A(p):  z := q((p, p)); a := z; br B p
        B(p):  w := q((p, p)); u := (a, w); br X w     -- the second reply
```

The unused pair `u` keeps `a` read in both tables, so both have the same
register layout as #8415's tables.

A semantics where a reply is a function of the request identifies the two
tables. The finitary observations do not: successive replies to the same
request are independent.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

/-- `B`: `w := q((p, p)); u := (a, w); br X r`. -/
def repBlockB (r : Reg) : CFG.Block Reg Reg QR :=
  ⟨N 10, .let1 (N 3) (.app .q (.pair (.var (N 10)) (.var (N 10))))
    (.let1 (N 11) (.val (.pair (.var (N 7)) (.var (N 3)))) (.term (.br (N 9) (.var r))))⟩

/-- Two identical requests `q((p, p))`, then exit `X` with register `r`. -/
def repTable (r : Reg) : CFG Reg Reg QR :=
  ⟨.term (.br (N 0) (.var (N 10))), [(N 0, blockA .q (N 10) (N 10)), (N 2, repBlockB r)]⟩

/-- Returns the first reply, `a`. -/
abbrev firstR : CFG Reg Reg QR := repTable (N 7)

/-- Returns the second reply, `w`. -/
abbrev lastR : CFG Reg Reg QR := repTable (N 3)

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
