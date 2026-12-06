module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Defs

/-! # A refinement that the literal lockstep check rejects

This reuses #8415's signature, order `lo ≤ hi`, and tables `loR`, `hiR`.

`fwdR` computes what `loR` computes, with harmless differences:
- its blocks have other labels, `A = N 4` and `B = N 5`, and are listed in
  the other order;
- row `A` forwards the reply through a temporary before the write.

```
fwdR  A(p):  z := lo((p, a)); t := z; a := t; br B p
      B(p):  w := q((p, a)); br X w
```

`pairR` is #8415's table over related label pairs: `A` requests `(lo, hi)`
and `B` requests `(q, q)`. Its lower reading is `loR` and its upper reading
is `hiR`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

/-- `A` with forwarding through `t = N 12`, jumping to `B = N 5`. -/
def fwdBlockA : CFG.Block Reg Reg QR :=
  ⟨N 10, .let1 (N 1) (.app .lo (.pair (.var (N 10)) (.var (N 7))))
    (.let1 (N 12) (.val (.var (N 1))) (.let1 (N 7) (.val (.var (N 12))) (.term (.br (N 5) (.var (N 10))))))⟩

/-- Other labels, other order, and forwarding. -/
def fwdR : CFG Reg Reg QR := ⟨.term (.br (N 4) (.var (N 10))), [(N 5, blockB), (N 4, fwdBlockA)]⟩

/-- The pair `(lo, hi)`. -/
def loHi : LePair le := ⟨(.lo, .hi), rfl⟩

/-- The pair `(q, q)`. -/
def qq : LePair le := ⟨(.q, .q), rfl⟩

/-- **The paired table.** -/
def pairR : CFG Reg Reg (LePair le) :=
  ⟨.term (.br (N 0) (.var (N 10))),
    [(N 0, ⟨N 10, .let1 (N 1) (.app loHi (.pair (.var (N 10)) (.var (N 7))))
        (.let1 (N 7) (.val (.var (N 1))) (.term (.br (N 2) (.var (N 10)))))⟩),
     (N 2, ⟨N 10, .let1 (N 3) (.app qq (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 9) (.var (N 3))))⟩)]⟩

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
