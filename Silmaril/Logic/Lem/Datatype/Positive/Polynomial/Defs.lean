module

public import Silmaril.Logic.Lem.Datatype.Model.Thms

/-! # Finite positions and polynomial fields of an earlier nominal type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Polynomial
open Core

/-- The addresses of recursive children distinguish constructor slots,
product sides and list indices, even for equal values. -/
inductive Paths where
  | stop
  | hole
  | pair (x y : Paths)
  | many (n : Nat) (xs : Fin n → Paths)

def Paths.Index : Paths → Type
  | .stop => Empty
  | .hole => Unit
  | .pair x y => x.Index ⊕ y.Index
  | .many _ xs => Σ j, (xs j).Index

def Paths.enum : (p : Paths) → List p.Index
  | .stop => []
  | .hole => [()]
  | .pair x y => x.enum.map Sum.inl ++ y.enum.map Sum.inr
  | .many n xs => (List.finRange n).flatMap fun j => (xs j).enum.map (Sigma.mk j)

/-- The shape keeps all data independent of the recursive argument.
Only the designated paths receive values of the argument. -/
structure Container where
  Shape : Type
  paths : Shape → Paths

namespace Container
variable {A B : Type} (x y : Container)

abbrev Applied (A : Type) := Σ s : x.Shape, (x.paths s).Index → A

def fixed (S : Type) : Container := ⟨S, fun _ => .stop⟩
def param : Container := ⟨Unit, fun _ => .hole⟩
def pair : Container := ⟨x.Shape × y.Shape, fun s => .pair (x.paths s.1) (y.paths s.2)⟩
def many : Container := ⟨Σ n, Fin n → x.Shape, fun s => .many s.1 (fun j => x.paths (s.2 j))⟩

def fixedEquiv (S : Type) : S ≃ (fixed S).Applied A where
  toFun s := ⟨s, Empty.elim⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv v := congrArg (Sigma.mk v.1) (funext fun p => Empty.elim p)

def paramEquiv : A ≃ param.Applied A where
  toFun a := ⟨(), fun _ => a⟩
  invFun v := v.2 ()
  left_inv _ := rfl
  right_inv _ := rfl

def pairEquiv : x.Applied A × y.Applied A ≃ (x.pair y).Applied A where
  toFun v := ⟨(v.1.1, v.2.1), Sum.elim v.1.2 v.2.2⟩
  invFun v := (⟨v.1.1, v.2 ∘ Sum.inl⟩, ⟨v.1.2, v.2 ∘ Sum.inr⟩)
  left_inv _ := rfl
  right_inv v := congrArg (Sigma.mk v.1) (funext fun p => by cases p <;> rfl)

def manyEquiv : (Σ n, Fin n → x.Applied A) ≃ x.many.Applied A where
  toFun v := ⟨⟨v.1, fun j => (v.2 j).1⟩, fun p => (v.2 p.1).2 p.2⟩
  invFun v := ⟨v.1.1, fun j => ⟨v.1.2 j, fun p => v.2 ⟨j, p⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Container

variable {n k : Nat}

/-- The same argument is used at every parameter leaf. The nominal
wrapper checks that it has exactly one ordinary parameter. -/
def accepts : Template n k → Bool
  | .param _ | .bool | .nat => true
  | .prod a b => accepts a && accepts b
  | .list a => accepts a
  | .arr .. | .named .. => false

def code : Template n k → Container
  | .param _ => .param
  | .bool => .fixed Bool
  | .nat => .fixed Nat
  | .prod a b => (code a).pair (code b)
  | .list a => (code a).many
  | .arr .. | .named .. => .param

/-- At every size and pointed argument, split and reconstruct the
original Core value. Unsupported templates have no equivalence here. -/
def equiv (D : TypeModel) (ν : Sizes k) (X : HOL.Pointed) :
    (t : Template n k) → accepts t → @Val n D (fun _ => X) (t.erase ν) ≃ (code t).Applied X.carrier
  | .param _, _ => Container.paramEquiv
  | .bool, _ => Container.fixedEquiv Bool
  | .nat, _ => Container.fixedEquiv Nat
  | .prod a b, h =>
    ((equiv D ν X a (Bool.and_eq_true_iff.mp h).1).prodCongr
      (equiv D ν X b (Bool.and_eq_true_iff.mp h).2)).trans ((code a).pairEquiv (code b))
  | .list a, h => ((equiv D ν X a h).listEquivOfEquiv.trans List.equivSigmaTuple).trans (code a).manyEquiv
  | .arr .., h | .named .., h => by contradiction

def initial : (t : Template n k) → (code t).Shape
  | .param _ | .arr .. | .named .. => ()
  | .bool => false
  | .nat => Nat.zero
  | .prod a b => (initial a, initial b)
  | .list _ => ⟨0, Fin.elim0⟩

/-- A list can be empty even if its element needs a child. -/
def empty? : (t : Template n k) → Option ((code t).Applied Empty)
  | .param _ | .arr .. | .named .. => none
  | .bool => some (Container.fixedEquiv Bool false)
  | .nat => some (Container.fixedEquiv Nat 0)
  | .prod a b => do return (code a).pairEquiv (code b) (← empty? a, ← empty? b)
  | .list a => some ((code a).manyEquiv ⟨0, Fin.elim0⟩)

end Silmaril.Logic.Lem.Datatype.Positive.Polynomial
