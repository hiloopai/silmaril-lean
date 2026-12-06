module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs

/-! # A reified witness for a refinement that lockstep rejects

Two visible requests `lo, hi : unit → unit + unit`, with `lo ≤ hi`. Both
tables have the formal `p` as their only input.

```
twoR   A(p):  x := lo(p); br B p
       B(p):  y := lo(p); br X y               -- exit with the second reply
loopR  E(p):  c := inl (); br C c              -- silent entry
       C(p):  y := hi(()); case p of inl → br D y | inr → br X y
       D(p):  c := inr (); br C c              -- silent row: count once more
```

`twoR` makes its two requests in two blocks. `loopR` makes them in one block
entered twice, counted by the block argument, through two silent rows. The
literal lockstep check rejects `twoR ⊑ loopR`.

`twoM` is a four-state paired machine:
- states 0 and 1 request `(lo, hi)` at `()`;
- state 1's successor is chosen by the reply's case tree, to state 2 on
  `inl` and to state 3 on `inr`;
- states 2 and 3 exit with that reply.

Its reified table `reify` uses the labels `N (20 + code)` and the binder
`N 50` for injections.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.ReifyExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)

abbrev Reg := ULift.{1} Nat

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- Two visible requests. -/
inductive QL : Type
  | lo
  | hi
  deriving DecidableEq

instance : HasTy QL (Ty Unit) := ⟨fun _ => .unit, fun _ => UU⟩
instance : HasEff QL Bool := ⟨fun _ => true⟩

/-- **The primitive order**: `lo ≤ hi`, and reflexivity. -/
def le : QL → QL → Bool := fun f g => decide (f = g) || (decide (f = .lo) && decide (g = .hi))

/-- Two requests in two blocks. -/
def twoR : CFG Reg Reg QL :=
  ⟨.term (.br (N 0) (.var (N 10))),
    [(N 0, ⟨N 10, .let1 (N 1) (.app .lo (.var (N 10))) (.term (.br (N 2) (.var (N 10))))⟩),
     (N 2, ⟨N 10, .let1 (N 3) (.app .lo (.var (N 10))) (.term (.br (N 9) (.var (N 3))))⟩)]⟩

/-- The visible row of `loopR`, counted by its argument. -/
def loopC : CFG.Block Reg Reg QL :=
  ⟨N 10, .let1 (N 7) (.app .hi .unit)
    (.term (.case (.val (.var (N 10))) (N 8) (.br (N 11) (.var (N 7))) (N 8) (.br (N 9) (.var (N 7)))))⟩

/-- The silent entry of `loopR`. -/
def loopE : CFG.Block Reg Reg QL := ⟨N 10, .let1 (N 5) (.inl .unit) (.term (.br (N 6) (.var (N 5))))⟩

/-- The silent counting row of `loopR`. -/
def loopD : CFG.Block Reg Reg QL := ⟨N 10, .let1 (N 5) (.inr .unit) (.term (.br (N 6) (.var (N 5))))⟩

/-- The same requests from one block entered twice. -/
def loopR : CFG Reg Reg QL :=
  ⟨.term (.br (N 4) (.var (N 10))), [(N 4, loopE), (N 6, loopC), (N 11, loopD)]⟩

abbrev exits : List Reg := [N 9]

abbrev exitD : Fin exits.length → Ty Unit := fun _ => UU

/-- Argument types: `C` and `D` take the counter. -/
def ptys : Reg → Ty Unit := fun ℓ => if ℓ = N 6 ∨ ℓ = N 11 then UU else .unit

/-- Injections are bound to `N 5` or `N 50`. -/
def ann : Reg → Option (Ty Unit) := fun x => if x = N 5 ∨ x = N 50 then some UU else none

/-- The related pair `(lo, hi)`. -/
def loHi : LePair le := ⟨(.lo, .hi), rfl⟩

/-- The nodes of the paired machine. -/
def twoNode : Fin 4 → PNode le 4 exitD
  | 0 => .req loHi PUnit.unit fun _ => 1
  | 1 => .req loHi PUnit.unit fun y => match y with
    | .inl _ => 2
    | .inr _ => 3
  | 2 => .exit 0 (.inl PUnit.unit)
  | 3 => .exit 0 (.inr PUnit.unit)

/-- **The paired machine.** -/
def twoM : PMachine le exitD Ty.unit := ⟨4, twoNode, fun _ => 0⟩

/-- Slot labels `N (20 + code)`. -/
def twoLab : Slot twoM.m → Reg := fun s => N (20 + s.code)

/-- Injections are bound to `N 50`. -/
def twoName : Ty Unit → Reg := fun _ => N 50

/-- **The reified paired table.** -/
abbrev twoPQ : CFG Reg Reg (LePair le) := reify (N 10) exits twoM twoLab twoName

/-- Silent rows: the dispatcher, the `prep` rows, and the `req` rows of exit
states. Labels of even code rank above odd ones. -/
def rk : Reg → Nat := fun ℓ => if ℓ.down % 2 = 0 then 1 else 0

/-- Entry rows: the dispatcher and the `prep` rows. -/
def ER : Reg → Bool := fun ℓ => decide (ℓ = N 20) || decide (ℓ.down % 2 = 1)

/-- The lower reading of the reified table. -/
abbrev loR : CFG Reg Reg QL := twoPQ.mapOp LePair.lo

/-- The upper reading of the reified table. -/
abbrev hiR : CFG Reg Reg QL := twoPQ.mapOp LePair.hi

/-- The lower reading in the silent-exit fragment. -/
def loS : SilentExitSource Reg Reg QL loR ([] : List (Reg × Ty Unit)) (N 10) rk ER where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 20
  entryBlock := (slotBlock (N 10) exits twoM twoLab twoName .dispatch).mapOp LePair.lo
  hentry := rfl
  hlookup := by decide
  hentryE := by decide

/-- The upper reading in the silent-exit fragment. -/
def hiS : SilentExitSource Reg Reg QL hiR ([] : List (Reg × Ty Unit)) (N 10) rk ER where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 20
  entryBlock := (slotBlock (N 10) exits twoM twoLab twoName .dispatch).mapOp LePair.hi
  hentry := rfl
  hlookup := by decide
  hentryE := by decide

/-- `twoR` in the silent-exit fragment, with no silent rows. -/
def twoS : SilentExitSource Reg Reg QL twoR ([] : List (Reg × Ty Unit)) (N 10) (fun _ => 0) (fun _ => false) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 0
  entryBlock := ⟨N 10, .let1 (N 1) (.app .lo (.var (N 10))) (.term (.br (N 2) (.var (N 10))))⟩
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

/-- `loopR` in the silent-exit fragment, entered silently. -/
def loopS : SilentExitSource Reg Reg QL loopR ([] : List (Reg × Ty Unit)) (N 10) (fun _ => 0)
    (fun ℓ => decide (ℓ = N 4)) where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 4
  entryBlock := loopE
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Elgot.ITree (Tree vis)

/-- The realization trees: two requests of `f` at `()`, then the second
reply. -/
def twoTree (f : QL) : Fin 4 → RTree Unit QL
  | 0 => vis (Event.call f .unit) fun _ => vis (Event.call f .unit) fun w => pure (packedExitValue 0 w)
  | 1 => vis (Event.call f .unit) fun w => pure (packedExitValue 0 w)
  | 2 => (pure (packedExitValue 0 (.inl .unit)) : Tree (Event QL (RAtom Unit QL)) _)
  | 3 => (pure (packedExitValue 0 (.inr .unit)) : Tree (Event QL (RAtom Unit QL)) _)

end Silmaril.Isotope.Bridge.NamedFlat.ReifyExample
