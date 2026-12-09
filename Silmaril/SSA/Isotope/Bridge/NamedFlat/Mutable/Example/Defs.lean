module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Defs

/-! # A writable register: a write before a backedge, read by the next request

The signature:
- `query n` is a visible request with operand `n`, answered by a number;
- `zero n` is a silent test.

There is one distinguished writable register `r = N 0`, initialized from the
RTL store. The table `loopR` has one block `A`, with parameter `p`:

```
y := query(r); r := y; t := zero(y);
case t x { br X2 y } z { br A () }
```

`A` reads `r` as its request operand, writes it once with the reply, and
then either leaves through the second ordered exit (`X2`, payload `y`) or
jumps back to `A`. The next request therefore reads the reply just
written. The ordered exits are `[X1, X2]`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.MutableExample

open Silmaril.SSA.LambdaRTL
open Silmaril.Elgot.ITree (Tree vis)
open LambdaSSA.Semantics.Interaction (Primitive)

abbrev Reg := ULift.{1} Nat
abbrev Atom := ULift.{1} Nat

/-- One fixed decision procedure for register names, so that every importer
elaborates the compilers at the same instance. -/
instance (priority := high) decReg : DecidableEq Reg
  | ⟨a⟩, ⟨b⟩ => if h : a = b then isTrue (congrArg ULift.up h) else isFalse fun e => h (congrArg ULift.down e)

/-- A register or label name. -/
abbrev N (k : Nat) : Reg := ⟨k⟩

def atom (n : Nat) : Value Atom := .atom ⟨n⟩

inductive Opcode
  | query
  | zero
  deriving DecidableEq

/-- The visible events: a request with its operand, answered by a number. -/
inductive Event : Type → Type
  | query (argument : Nat) : Event Nat

/-- `query` is a visible request; `zero` is a silent test. -/
def instr : Primitive Event Opcode Atom
  | .query, .atom a => vis (.query a.down) fun m => pure (atom m)
  | .zero, .atom a => if a.down = 0 then pure (.inl .unit) else pure (.inr .unit)
  | _, _ => Silmaril.Elgot.ITree.diverge

/-- The single base sort, of numbers. -/
inductive Sort1 : Type 1
  | num
  deriving DecidableEq

def num : Ty Sort1 := .base .num

instance : HasTy Opcode (Ty Sort1) where
  src
    | .query => num
    | .zero => num
  trg
    | .query => num
    | .zero => .coprod .unit .unit

/-- The block `A`. -/
def loopBlock : CFG.Block Reg Reg Opcode :=
  ⟨N 1, .let1 (N 2) (.app .query (.var (N 0))) (.let1 (N 0) (.val (.var (N 2)))
    (.let1 (N 3) (.app .zero (.var (N 2)))
      (.term (.case (.val (.var (N 3))) (N 4) (.br (N 9) (.var (N 2))) (N 5) (.br (N 10) .unit)))))⟩

/-- The table: the entry jumps to `A = N 10`. -/
def loopR : CFG Reg Reg Opcode := ⟨.term (.br (N 10) .unit), [(N 10, loopBlock)]⟩

/-- The ordered exits `[X1, X2] = [N 8, N 9]`. -/
abbrev exits : List Reg := [N 8, N 9]

/-- The writable register is the single input name, read from the store. -/
abbrev names : Fin 1 → Reg := fun _ => N 0

/-- The input context: `r : num`. -/
abbrev inputTypes : BoundCtx (Ty Sort1) 1 := (BoundCtx.nil : BoundCtx (Ty Sort1) 0).snoc num

/-- The versioned row type: the original argument, then the packet
`(r, ())` carrying the live value of `r`. -/
abbrev rowType : Ty Sort1 := .product .unit (.product num .unit)

end Silmaril.Isotope.Bridge.NamedFlat.MutableExample
