module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # Two blocks with different argument types

The signature has two fully visible requests:
- `qa : unit + unit → unit + unit` reads the register;
- `qb : (unit + unit) × (unit + unit) → unit + unit` reads the block argument
  and the register.

There is one Boolean register `a = N 7`. Both blocks use the formal
`p = N 10`. Block `A = N 0` takes `p : unit` and is the entry; block
`B = N 2` takes `p : unit + unit`.

```
A(p : unit):  y := qa(a); a := inl ();
              case y x { br X () } w { br B y }
B(p : Bool):  z := qb((p, a));
              case z x { br B z } w { br X () }
```

`A`'s branch passes the reply `y` as `B`'s argument, independently of the
register write `a := inl ()`. `B`'s backedge changes the argument to the new
reply `z` and leaves the register unchanged. `staleArgR` differs only in
`B`'s backedge, which passes the stale argument `p`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.ArgExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- Two visible requests. -/
inductive QA : Type
  | qa
  | qb
  deriving DecidableEq

instance : HasTy QA (Ty Unit) := ⟨fun | .qa => UU | .qb => .product UU UU, fun _ => UU⟩
instance : HasEff QA Bool := ⟨fun _ => true⟩

/-- Block `A`: `y := qa(a); a := inl (); case y …`. -/
def blockA : CFG.Block Reg Reg QA :=
  ⟨N 10, .let1 (N 1) (.app .qa (.var (N 7))) (.let1 (N 7) (.inl .unit)
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 2) (.var (N 1))))))⟩

/-- Block `B`: `z := qb((p, a)); case z …`, looping with the new argument. -/
def blockB : CFG.Block Reg Reg QA :=
  ⟨N 10, .let1 (N 3) (.app .qb (.pair (.var (N 10)) (.var (N 7))))
    (.term (.case (.val (.var (N 3))) (N 20) (.br (N 2) (.var (N 3))) (N 21) (.br (N 9) .unit)))⟩

/-- The variant of `B` whose backedge passes the stale argument. -/
def staleBlockB : CFG.Block Reg Reg QA :=
  ⟨N 10, .let1 (N 3) (.app .qb (.pair (.var (N 10)) (.var (N 7))))
    (.term (.case (.val (.var (N 3))) (N 20) (.br (N 2) (.var (N 10))) (N 21) (.br (N 9) .unit)))⟩

def argR : CFG Reg Reg QA := ⟨.term (.br (N 0) .unit), [(N 0, blockA), (N 2, blockB)]⟩

def staleArgR : CFG Reg Reg QA := ⟨.term (.br (N 0) .unit), [(N 0, blockA), (N 2, staleBlockB)]⟩

abbrev exits : List Reg := [N 9]

/-- The exit carries `()`. -/
abbrev exitD : Fin 1 → Ty Unit := fun _ => .unit

/-- The register layout: one Boolean `a = N 7`. -/
abbrev regs : List (Reg × Ty Unit) := [(N 7, UU)]

/-- Argument types: `B` takes a Boolean, every other label `unit`. -/
abbrev ptys : Reg → Ty Unit := fun ℓ => if ℓ = N 2 then UU else .unit

/-- Row `A` of both elaborations. It unpacks `p₀ = (p, (a, ()))`, requests
`qa(a)`, writes `a' := inl ()`, and on `inr` jumps to `B` (row `1`) with
`(y, (a', ()))`: the reply as the argument and the written register. -/
def rowA : LambdaSSA.Flat QA 3 2 :=
  .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .qa (.bv 1)) (.let₁ (.inl .unit)
    (.case (.bv 1) (.br 2 .unit) (.br 1 (.pair (.bv 2) (.pair (.bv 1) .unit)))))))

/-- The versioned elaboration of `argR`. The entry jumps to `A` with
`((), (a₀, ()))`. Row `B` requests `qb((p, a))`, and its backedge carries
`(z, (a, ()))`: the new argument and the unchanged register. -/
def argG : LambdaSSA.FiniteCFG QA 2 1 1 :=
  ⟨.br 0 (.pair .unit (.pair (.bv 0) .unit)), fun j => if j = 0 then rowA else
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .qb (.pair (.bv 3) (.bv 1)))
      (.case (.bv 0) (.br 1 (.pair (.bv 1) (.pair (.bv 3) .unit))) (.br 2 .unit))))⟩

/-- The versioned elaboration of `staleArgR`: `B`'s backedge carries
`(p, (a, ()))`, the stale argument. -/
def staleArgG : LambdaSSA.FiniteCFG QA 2 1 1 :=
  ⟨.br 0 (.pair .unit (.pair (.bv 0) .unit)), fun j => if j = 0 then rowA else
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .qb (.pair (.bv 3) (.bv 1)))
      (.case (.bv 0) (.br 1 (.pair (.bv 5) (.pair (.bv 3) .unit))) (.br 2 .unit))))⟩

end Silmaril.Isotope.Bridge.NamedFlat.ArgExample
