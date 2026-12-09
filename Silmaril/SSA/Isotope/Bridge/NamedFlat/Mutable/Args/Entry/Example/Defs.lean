module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # A Boolean entry argument

The signature has two fully visible requests:
- `qa : unit + unit → unit + unit` reads the register;
- `qb : (unit + unit) × (unit + unit) → unit + unit` reads the block argument
  and the register.

There is one Boolean register `a = N 7`. Both blocks use the formal
`p = N 10`, and both take `p : unit + unit`. The entry is `br A p`: it
passes the initial value of `p`, an external Boolean input, independent of
the initial value of `a`.

```
entry:        br A p
A(p : Bool):  y := qa(a);
              case y x { br X () } w { br B p }
B(p : Bool):  z := qb((p, a)); br X ()
```

`A`'s request reads only the register, and `B`'s reads both. `resetR`
differs only in `A`, which resets the argument (`p := inl ()`) before
forwarding it.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.EntryExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- Two visible requests. -/
inductive QE : Type
  | qa
  | qb
  deriving DecidableEq

instance : HasTy QE (Ty Unit) := ⟨fun | .qa => UU | .qb => .product UU UU, fun _ => UU⟩
instance : HasEff QE Bool := ⟨fun _ => true⟩

/-- Block `A`: `y := qa(a); case y …`, forwarding the argument to `B`. -/
def blockA : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 1) (.app .qa (.var (N 7)))
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 2) (.var (N 10)))))⟩

/-- Block `B`: `z := qb((p, a)); br X ()`. -/
def blockB : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 3) (.app .qb (.pair (.var (N 10)) (.var (N 7)))) (.term (.br (N 9) .unit))⟩

/-- The variant of `A` that resets the argument before forwarding it. -/
def resetBlockA : CFG.Block Reg Reg QE :=
  ⟨N 10, .let1 (N 1) (.app .qa (.var (N 7))) (.let1 (N 10) (.inl .unit)
    (.term (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 2) (.var (N 10))))))⟩

def entryR : CFG Reg Reg QE := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, blockA), (N 2, blockB)]⟩

def resetR : CFG Reg Reg QE := ⟨.term (.br (N 0) (.var (N 10))), [(N 0, resetBlockA), (N 2, blockB)]⟩

abbrev exits : List Reg := [N 9]

/-- The exit carries `()`. -/
abbrev exitD : Fin 1 → Ty Unit := fun _ => .unit

/-- The register layout: one Boolean `a = N 7`. -/
abbrev regs : List (Reg × Ty Unit) := [(N 7, UU)]

/-- Every label takes a Boolean. -/
abbrev ptys : Reg → Ty Unit := fun _ => UU

/-- The inputs: the entry argument `p = N 10 : unit + unit`, then `a`. -/
abbrev ins : List (Reg × Ty Unit) := entryIns (N 10) UU regs

/-- The reset needs a declared type for its write to `p`. -/
abbrev resetAnn : Reg → Option (Ty Unit) := fun x => if x = N 10 then some UU else none

/-- Row `B` of both elaborations: it unpacks `(p, (a, ()))` and requests
`qb((p, a))`. -/
def rowB : LambdaSSA.Flat QE 3 3 :=
  .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .qb (.pair (.bv 3) (.bv 1))) (.br 2 .unit)))

/-- The versioned elaboration of `entryR`. The entry jumps to `A` with
`(bv 0, (bv 1, ()))`: the entry argument and the initial register. Row `A`
requests `qa(a)` and, on `inr`, forwards `(p, (a, ()))` to `B`. -/
def entryG : LambdaSSA.FiniteCFG QE 2 1 2 :=
  ⟨.br 0 (.pair (.bv 0) (.pair (.bv 1) .unit)), fun j => if j = 0 then
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .qa (.bv 1))
      (.case (.bv 0) (.br 2 .unit) (.br 1 (.pair (.bv 5) (.pair (.bv 3) .unit))))))
    else rowB⟩

/-- The versioned elaboration of `resetR`: row `A` forwards the reset
`(inl (), (a, ()))`. -/
def resetG : LambdaSSA.FiniteCFG QE 2 1 2 :=
  ⟨.br 0 (.pair (.bv 0) (.pair (.bv 1) .unit)), fun j => if j = 0 then
    .let₂ (.bv 0) (.let₂ (.bv 0) (.let₁ (.op .qa (.bv 1)) (.let₁ (.inl .unit)
      (.case (.bv 1) (.br 2 .unit) (.br 1 (.pair (.bv 1) (.pair (.bv 4) .unit)))))))
    else rowB⟩

end Silmaril.Isotope.Bridge.NamedFlat.EntryExample
