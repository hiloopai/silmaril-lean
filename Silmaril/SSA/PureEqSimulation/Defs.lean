module

public import Silmaril.SSA.PureEq.Thms
public import Silmaril.SSA.AlgebraicExamples.Thms

/-! Interpret a caller's single-width pure vocabulary in algebraic SSA.
See Neel Krishnaswami's SSA attribution in NOTICES/KrishnaswamiSSA. -/

@[expose] public section
namespace Silmaril.SSA.PureEqSimulation
open AlgebraicSimulation

abbrev Word (s : PureEq.Signature) := BitVec s.width
abbrev Inputs (s : PureEq.Signature) := Fin s.inputs.length → Word s

/-- Keep the exact slot, arity and builtin tag of every operation. -/
inductive Op (s : PureEq.Signature) : List Type → Type → Type
  | unary (i : Fin s.unary.length) : Op s [Word s] (Word s)
  | binary (op : PureEq.Binary s) : Op s [Word s, Word s] (Word s)

variable {s : PureEq.Signature} {W E : Type}

def builtin (op : PureEq.Binary s) (f : Word s → Word s → Word s) : Equation (Op s) where
  Input := Word s × Word s
  Result := Word s
  guard _ := True
  lhs := .app (.binary op) (.wire fun x => (x.1, x.2, ()))
  rhs := .wire fun x => f x.1 x.2

/-- Only the two builtins have laws. The named operations remain arbitrary. -/
def signature (s : PureEq.Signature) : Signature where
  pure := Op s
  ordered _ _ := Empty
  laws e := e = builtin .add (· + ·) ∨ e = builtin .xor (· ^^^ ·)

/-- Embed the expression tree, preserving operand order. -/
def translate : PureEq.Term s → Term (signature s).pure (Inputs s) (Word s)
  | .input i => .wire fun x => x i
  | .zero => .wire fun _ => 0
  | .unary i a => .app (.unary i) (.pair (translate a) (.wire fun _ => ()))
  | .binary op a b => .app (.binary op)
      (.pair (translate a) (.pair (translate b) (.wire fun _ => ())))

/-- Read every named function from the same CFG model at the current input. -/
def atInput (M : Model (signature s) W E) (x : Inputs s) : PureEq.Model s where
  input := x
  unary i a := M.pure (.unary i) (a, ())
  binary i a b := M.pure (.binary (.symbol i)) (a, b, ())

/-- Construct a lawful interpretation from any functions on the declared slots. -/
def assign (m : PureEq.Model s) : Pure (Op s)
  | _, _, .unary i, (a, ()) => m.unary i a
  | _, _, .binary op, (a, b, ()) => op.eval m a b

def model (m : PureEq.Model s) : Model (signature s) W E where
  pure := assign m
  ordered op := Empty.elim op
  lawful _ h := by rcases h with rfl | rfl <;> exact fun _ _ => rfl

/-- Rewrite the right arm while changing the packet layout and
speculating both pure arms in a single block. -/
def diamond {Z : Type} (goal : PureEq.Equation s) (other : PureEq.Term s)
    (join : Term (signature s).pure (Word s) Z) (guard : Bool × Inputs s → W → Prop) :
    Sentence (signature s) (Bool × Inputs s) W (Z × W) where
  guard := guard
  source := AlgebraicExamples.Diamond.branched
    (fun b => translate (if b then goal.lhs else other)) join
  target := AlgebraicExamples.Diamond.eager
    (fun b => translate (if b then goal.rhs else other)) join

namespace Example

def slots : PureEq.Signature := ⟨8, ["a", "b"], ["scale"], ["blend"]⟩

def a : PureEq.Term slots := .input ⟨0, by decide⟩
def b : PureEq.Term slots := .input ⟨1, by decide⟩
def scale : PureEq.Term slots → PureEq.Term slots := .unary ⟨0, by decide⟩
def blend : PureEq.Term slots → PureEq.Term slots → PureEq.Term slots :=
  .binary (.symbol ⟨0, by decide⟩)

def premise : PureEq.Equation slots := ⟨a, b⟩
def rewriteArm : PureEq.Equation slots := ⟨blend a (scale b), blend b (scale a)⟩

/-- A hand-written explanation uses the premise in both directions.
No commutativity or other algebraic law on the named functions is assumed. -/
def certificate : PureEq.Certificate where
  signature := slots
  nodes := [.input 0, .input 1, .unary 0 1, .unary 0 0, .binary 0 0 2, .binary 0 1 3]
  premises := [⟨0, 1⟩]
  lhs := 4
  rhs := 5
  steps := [⟨0, 1, false, .premise 0⟩, ⟨1, 0, true, .premise 0⟩,
    ⟨2, 3, false, .cong [1]⟩, ⟨4, 5, false, .cong [0, 2]⟩]

def admitted (input : Bool × Inputs slots) (_ : W) : Prop :=
  input.1 = true → input.2 ⟨0, by decide⟩ = input.2 ⟨1, by decide⟩

def comparison (guard : Bool × Inputs slots → W → Prop) :=
  diamond rewriteArm (.binary .xor a b) (.wire id) guard

def inputs (a b : BitVec 8) : Inputs slots := fun i => if i.val = 0 then a else b

def concrete : Model (signature slots) Unit Empty :=
  model ⟨inputs 0 0, fun _ x => x + 1, fun _ x y => x + (y + y)⟩

end Example
end Silmaril.SSA.PureEqSimulation
