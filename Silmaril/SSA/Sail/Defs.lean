module

public import Init.Data.BitVec
public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Defs

/-! # Sail-style pure bitvector dialect for ISA arithmetic

A typed deep embedding of the pure, state-free bitvector fragment that
Sail ISA semantics use for fixed-width and width-changing operations.

Same-width operations: `addi`, `xori`, `andi`, `ori`, `subi`.
Width-changing operations: `concat`, `zext`, `sext`, `extractLsb`.

## Design
- Widths use `{n : Nat // 0 < n}` with proof obligations in ordinary
  integer arithmetic, not modular bitvector constraints.  `concat m n`
  produces width `m.val + n.val` proved positive by `Nat.add_pos_left`;
  `extractLsb hi lo` produces `hi - lo + 1` proved positive by
  `Nat.succ_pos`.
- `Block.denote` is a total function `Env Γ → BitVec w.val`.
- `Block.toLambdaSSA` lowers every block to a LambdaSSA term;
  `Silmaril.Sail.BitVec.Thms` proves the two denotations agree.

## Reference
Tiny x86 (REMS, 229bd8448937042baa51b0a2d14bc437929b0dce) exercises
64-bit width arithmetic; representative examples at that width appear in
`Silmaril.Sail.BitVec.Thms`.
-/

@[expose] public section

namespace Silmaril.Sail.BitVec

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics (extend)

/-! ## Widths and typed variables -/

/-- A positive-width bitvector type annotation. -/
abbrev Width := { n : Nat // 0 < n }

/-- A reference to an earlier definition or block argument, newest first. -/
inductive Var : List Width → Width → Type where
  | here {Γ : List Width} {w : Width} : Var (w :: Γ) w
  | there {Γ : List Width} {w v : Width} : Var Γ w → Var (v :: Γ) w

/-- The corresponding LambdaSSA de Bruijn index. -/
def Var.index {Γ : List Width} {w : Width} : Var Γ w → Nat
  | .here => 0
  | .there x => x.index + 1

/-- A value assignment for a typed context. -/
inductive Env : List Width → Type where
  | nil : Env []
  | cons {Γ : List Width} {w : Width} : BitVec w.val → Env Γ → Env (w :: Γ)

/-- Extract the value at a typed position. -/
def Env.get {Γ : List Width} {w : Width} (env : Env Γ) : Var Γ w → BitVec w.val
  | .here => let .cons a _ := env; a
  | .there x => let .cons _ env := env; env.get x

/-! ## Same-width binary operations -/

/-- Binary operations on bitvectors of a common width. -/
inductive BinOp where
  | addi
  | xori
  | andi
  | ori
  | subi

/-- Modular and bitwise semantics for same-width binary operations. -/
def BinOp.denote (op : BinOp) {w : Nat} (x y : BitVec w) : BitVec w :=
  match op with
  | .addi => x + y
  | .xori => x ^^^ y
  | .andi => x &&& y
  | .ori  => x ||| y
  | .subi => x - y

/-! ## Typed right-hand sides (deep embedding) -/

/-- A primitive expression in a Sail arithmetic block.
    Width-changing constructors carry both source and target widths;
    all width arithmetic uses ordinary `Nat` inequalities. -/
inductive Rhs (Γ : List Width) : Width → Type where
  | constant {w : Width} (value : BitVec w.val) : Rhs Γ w
  | binary {w : Width} (op : BinOp) (lhs rhs : Var Γ w) : Rhs Γ w
  | concat (m n : Width) (lhs : Var Γ m) (rhs : Var Γ n) :
      Rhs Γ ⟨m.val + n.val, Nat.add_pos_left m.property n.val⟩
  | zext {m : Width} (n : Width) (h : m.val ≤ n.val) (src : Var Γ m) : Rhs Γ n
  | sext {m : Width} (n : Width) (hpos : 0 < m.val) (h : m.val ≤ n.val) (src : Var Γ m) : Rhs Γ n
  | extractLsb {n : Width} (hi lo : Nat) (hlo : lo ≤ hi) (hhi : hi < n.val) (src : Var Γ n) :
      Rhs Γ ⟨hi - lo + 1, Nat.succ_pos _⟩

/-- Total denotation: evaluate a right-hand side against an environment. -/
def Rhs.denote {Γ : List Width} {w : Width} : Rhs Γ w → Env Γ → BitVec w.val
  | .constant value, _     => value
  | .binary op x y, env    => op.denote (env.get x) (env.get y)
  | .concat _ _ x y, env   => BitVec.append (env.get x) (env.get y)
  | .zext n _ src, env     => BitVec.zeroExtend n.val (env.get src)
  | .sext n _ _ src, env   => BitVec.signExtend n.val (env.get src)
  | .extractLsb hi lo _ _ src, env => (env.get src).extractLsb hi lo

/-! ## Typed SSA blocks -/

/-- A straight-line SSA block: a sequence of let-bindings followed by a yield.
    Each `letOp` binds the result of one right-hand side, possibly at a
    different width from the block result. -/
inductive Block : List Width → Width → Type where
  | yield {Γ : List Width} {w : Width} (result : Var Γ w) : Block Γ w
  | letOp {Γ : List Width} {v w : Width} (rhs : Rhs Γ v) (rest : Block (v :: Γ) w) :
      Block Γ w

/-- Total denotation of a block as a function from its typed input environment. -/
def Block.denote {Γ : List Width} {w : Width} : Block Γ w → Env Γ → BitVec w.val
  | .yield x, env     => env.get x
  | .letOp rhs rest, env => rest.denote (.cons (rhs.denote env) env)

/-! ## LambdaSSA integration -/

/-- Atom type: a bitvector at a known positive width. -/
abbrev Atom := (w : Width) × BitVec w.val

/-- Wrap a typed bitvector as a LambdaSSA value. -/
def word {w : Width} (value : BitVec w.val) : Value Atom := .atom ⟨w, value⟩

/-- Extract a bitvector of the requested width from a LambdaSSA value. -/
def readWord (w : Width) : Value Atom → Option (BitVec w.val)
  | .atom ⟨v, bits⟩ => if same : v = w then some (same ▸ bits) else none
  | _ => none

/-- Lift a typed environment to the LambdaSSA de Bruijn environment. -/
def Env.toLambdaSSA {Γ : List Width} (env : Env Γ)
    (tail : Semantics.Env Atom := fun _ => .unit) : Semantics.Env Atom :=
  match env with
  | .nil => tail
  | .cons value env => extend (env.toLambdaSSA tail) (word value)

/-- Primitive instructions for the Sail bitvector dialect.
    Each constructor corresponds to one `Rhs` constructor. -/
inductive Prim where
  | constant (w : Width) (value : BitVec w.val)
  | binary (op : BinOp) (w : Width)
  | concat (m n : Width)
  | zext (m n : Width) (h : m.val ≤ n.val)
  | sext (m n : Width) (hpos : 0 < m.val) (h : m.val ≤ n.val)
  | extractLsb (n : Width) (hi lo : Nat) (hlo : lo ≤ hi) (hhi : hi < n.val)

instance : HasTy Prim (Ty Width) where
  src
    | .constant .. => .unit
    | .binary _ w  => .product (.base w) (.base w)
    | .concat m n  => .product (.base m) (.base n)
    | .zext m _ _  => .base m
    | .sext m _ _ _ => .base m
    | .extractLsb n .. => .base n
  trg
    | .constant w _  => .base w
    | .binary _ w    => .base w
    | .concat m n    => .base ⟨m.val + n.val, Nat.add_pos_left m.property n.val⟩
    | .zext _ n _    => .base n
    | .sext _ n _ _  => .base n
    | .extractLsb _ hi lo .. => .base ⟨hi - lo + 1, Nat.succ_pos _⟩

/-- Total execution function for Sail primitives on runtime values. -/
def Prim.run : Prim → Value Atom → Option (Value Atom)
  | .constant _ value, .unit => some (word value)
  | .binary op w, .pair x y => do
      let bx ← readWord w x
      let by' ← readWord w y
      return word (op.denote bx by')
  | .concat m n, .pair x y => do
      let bx ← readWord m x
      let by' ← readWord n y
      return @word ⟨m.val + n.val, Nat.add_pos_left m.property n.val⟩ (BitVec.append bx by')
  | .zext m n _, x => do
      let v ← readWord m x
      return word (w := n) (BitVec.zeroExtend n.val v)
  | .sext m n _ _, x => do
      let v ← readWord m x
      return word (w := n) (BitVec.signExtend n.val v)
  | .extractLsb n hi lo _ _, x => do
      let v ← readWord n x
      return @word ⟨hi - lo + 1, Nat.succ_pos _⟩ (v.extractLsb hi lo)
  | _, _ => none

/-- The state-free instruction relation used by the LambdaSSA evaluator. -/
def instr (op : Prim) (arg : Value Atom) (_ : Unit) (result : Value Atom) (_ : Unit) : Prop :=
  op.run arg = some result

/-! ## Lowering to LambdaSSA terms -/

/-- Lower a right-hand side to a LambdaSSA expression. -/
def Rhs.toLambdaSSA {Γ : List Width} {w : Width} : Rhs Γ w → Tm Prim
  | .constant value               => .op (.constant w value) .unit
  | .binary op x y                => .op (.binary op w) (.pair (.var x.index) (.var y.index))
  | .concat m n x y               => .op (.concat m n) (.pair (.var x.index) (.var y.index))
  | @Rhs.zext _ m n h src         => .op (.zext m n h) (.var src.index)
  | @Rhs.sext _ m n hpos h src    => .op (.sext m n hpos h) (.var src.index)
  | @Rhs.extractLsb _ n hi lo hlo hhi src => .op (.extractLsb n hi lo hlo hhi) (.var src.index)

/-- Lower a block to a LambdaSSA term (without region wrapper). -/
def Block.toTerm {Γ : List Width} {w : Width} : Block Γ w → Tm Prim
  | .yield x        => .var x.index
  | .letOp rhs rest => .let₁ rhs.toLambdaSSA rest.toTerm

/-- Lower a block to a single-exit LambdaSSA region. -/
def Block.toLambdaSSA {Γ : List Width} {w : Width} (block : Block Γ w) : Region Prim :=
  .br 0 block.toTerm

/-! ## Concrete widths and examples -/

/-- 32-bit word type (matches Tiny x86 half-word). -/
def w32 : Width := ⟨32, by norm_num⟩

/-- 64-bit word type (Tiny x86 general-purpose register width,
    REMS 229bd8448937042baa51b0a2d14bc437929b0dce). -/
def w64 : Width := ⟨64, by norm_num⟩

/-- A 64-bit add-then-xor block:
    let r₁ = x + y
    let r₂ = r₁ ⊕ z
    yield r₂ -/
def ex_add_xor : Block [w64, w64, w64] w64 :=
  .letOp (.binary .addi .here (.there .here))
  (.letOp (.binary .xori .here (.there (.there (.there .here))))
  (.yield .here))

/-- A concat block: pack two 32-bit halves into a 64-bit word.
    Uses the width-changing `concat` operation.
    Note: `w32.val + w32.val = 32 + 32 = 64 = w64.val`. -/
def ex_concat : Block [w32, w32] ⟨w32.val + w32.val, Nat.add_pos_left w32.property w32.val⟩ :=
  .letOp (.concat w32 w32 .here (.there .here))
  (.yield .here)

end Silmaril.Sail.BitVec

end
