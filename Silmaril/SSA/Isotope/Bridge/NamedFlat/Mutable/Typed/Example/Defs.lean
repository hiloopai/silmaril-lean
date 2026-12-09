module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Defs

/-! # A register write outside the inferable fragment

`injR` writes the constant `r := inl ()` before its backedge. The injection
has no type annotation, so `opTy` cannot infer it, and the table is not in
the typed fragment. Both #8227 tables, the written `loopR` (`r := y`) and the
unwritten `staleR`, use only variables, `unit` and the primitive, so they are
in it.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RegisterExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp)
open ObserveExample (N)

/-- Block `A` writing a constant injection: `y := query(r); r := inl (); case y …`. -/
def injBlock : CFG.Block Reg Reg QOp :=
  ⟨N 10, .let1 (N 1) (.app .query (.var (N 7))) (.let1 (N 7) (.inl .unit)
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit))))⟩

def injR : CFG Reg Reg QOp := ⟨.term (.br (N 0) .unit), [(N 0, injBlock)]⟩

end Silmaril.Isotope.Bridge.NamedFlat.RegisterExample
