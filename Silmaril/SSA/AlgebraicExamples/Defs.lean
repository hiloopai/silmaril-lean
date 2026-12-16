module

public import Silmaril.SSA.AlgebraicSimulation.Thms

/-! Original examples using Silmaril's SSA control-flow API.
See Neel Krishnaswami's SSA attribution in NOTICES/KrishnaswamiSSA. -/

@[expose] public section
namespace Silmaril.SSA.AlgebraicExamples
open AlgebraicSimulation

namespace Diamond

variable {S : Signature} {X Y Z W : Type}

inductive Label
  | entry
  | arm (right : Bool)
  | join

def packet (X Y : Type) : Label → Type
  | .entry => Bool × X
  | .arm _ => X
  | .join => Y

/-- Pass the selected arm's result as the join argument. -/
def branched (arm : Bool → Term S.pure X Y) (join : Term S.pure Y Z) :
    CFG S (Bool × X) W (Z × W) where
  Label := Label
  Packet := packet X Y
  Boundary := Z
  enter i := ⟨.entry, i⟩
  block
    | ⟨.entry, (b, x)⟩ => .done (.inl ⟨.arm b, x⟩)
    | ⟨.arm b, x⟩ => .compute (arm b) x fun y => .done (.inl ⟨.join, y⟩)
    | ⟨.join, y⟩ => .compute join y fun z => .done (.inr z)
  observe z w := (z, w)

/-- One block with reversed input layout. Evaluate both arms before
selecting the join value. This speculation relies on total purity. -/
def eager (arm : Bool → Term S.pure X Y) (join : Term S.pure Y Z) :
    CFG S (Bool × X) W (Z × W) where
  Label := Unit
  Packet _ := X × Bool
  Boundary := Z
  enter i := ⟨(), i.2, i.1⟩
  block j :=
    .compute (arm false) j.2.1 fun l =>
    .compute (arm true) j.2.1 fun r =>
    .compute join (if j.2.2 then r else l) fun z => .done (.inr z)
  observe z w := (z, w)

def comparison (arm : Bool → Term S.pure X Y) (join : Term S.pure Y Z) :
    Sentence S (Bool × X) W (Z × W) :=
  ⟨fun _ _ => True, branched arm join, eager arm join⟩

end Diamond

/-- The examples separate self-division from ordered writes. -/
inductive Arithmetic : List Type → Type → Type
  | quotient : Arithmetic [Nat, Nat] Nat

inductive Output : List Type → Type → Type
  | emit : Output [Bool] Unit

def selfDivision : Equation Arithmetic where
  Input := Nat
  Result := Nat
  guard x := 0 < x
  lhs := .app .quotient (.wire fun x => (x, x, ()))
  rhs := .wire fun _ => 1

def signature : Signature := ⟨Arithmetic, Output, (· = selfDivision)⟩

def arithmetic : Pure Arithmetic
  | _, _, .quotient, (a, b, ()) => a / b

def output : Ordered Output Unit Bool
  | _, _, .emit, (b, ()), w => ((), w, [b])

def model : Model signature Unit Bool where
  pure := arithmetic
  ordered := output
  lawful e h := by
    change e = selfDivision at h
    subst e
    exact fun x hx => Nat.div_self hx

def divide (guard : Nat → Prop) : Sentence signature Nat Unit Nat :=
  ⟨fun i _ => guard i, .returnTerm selfDivision.lhs, .returnTerm selfDivision.rhs⟩

/-- The return value and world are independent of the event order. -/
def writes (first second : Bool) : CFG signature Unit Unit Unit where
  Label := Unit
  Packet _ := Unit
  Boundary := Unit
  enter _ := ⟨(), ()⟩
  block _ :=
    .effect Output.emit (first, ()) fun _ =>
    .effect Output.emit (second, ()) fun _ => .done (.inr ())
  observe z _ := z

def reordered : Sentence signature Unit Unit Unit :=
  ⟨fun _ _ => True, writes false true, writes true false⟩

end Silmaril.SSA.AlgebraicExamples
