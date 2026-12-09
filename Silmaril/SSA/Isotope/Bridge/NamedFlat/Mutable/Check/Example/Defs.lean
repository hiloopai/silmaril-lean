module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Example.Defs

/-! # Injection writes against expected types

- `injR` (#8242's boundary case) writes `r := inl ()` before its backedge.
  The register is declared at `unit + unit`, so the injection checks
  against it.
- `injBadR` writes `r := inl y`, with the reply `y : unit + unit`. The
  expected left summand is `unit`, so the check rejects it.
- `freshR` initializes a fresh binder `t := inl ()`, which no jump reads. `t`
  has no declared type, so it needs an explicit annotation.

`injG` is the versioned elaboration of `injR`, checked against the compiler.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RegisterExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp)
open ObserveExample (N)

/-- `y := query(r); r := inl y; case y …`: the payload has the wrong type. -/
def injBadBlock : CFG.Block Reg Reg QOp :=
  ⟨N 10, .let1 (N 1) (.app .query (.var (N 7))) (.let1 (N 7) (.inl (.var (N 1)))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit))))⟩

def injBadR : CFG Reg Reg QOp := ⟨.term (.br (N 0) .unit), [(N 0, injBadBlock)]⟩

/-- `y := query(r); t := inl (); r := y; case y …`: a fresh injected binder. -/
def freshBlock : CFG.Block Reg Reg QOp :=
  ⟨N 10, .let1 (N 1) (.app .query (.var (N 7))) (.let1 (N 3) (.inl .unit) (.let1 (N 7) (.val (.var (N 1)))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit)))))⟩

def freshR : CFG Reg Reg QOp := ⟨.term (.br (N 0) .unit), [(N 0, freshBlock)]⟩

/-- The versioned elaboration of `injR`: the written `inl ()` is carried on
the backedge. -/
def injG : LambdaSSA.FiniteCFG QOp 1 2 1 :=
  ⟨.br 0 (.pair .unit (.pair (.bv 0) .unit)), fun _ =>
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .query (.bv 1)) (.let₁ (.inl .unit)
      (.case (.bv 1) (.br 2 .unit) (.br 0 (.pair .unit (.pair (.bv 1) .unit)))))))⟩

end Silmaril.Isotope.Bridge.NamedFlat.RegisterExample
