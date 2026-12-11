module

public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Thms
public import Silmaril.Logic.Lem.Pattern.Observation.Thms

/-! # Pattern observations with open type parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Coverage
open Core
open Pattern (Bits Path Observations)

abbrev Code (a : HOL.Pointed) := a.carrier → Bits
abbrev Codes {n} (δ : TyEnv n) := (i : Fin n) → Code (δ i)
variable {D : TypeModel} {n m : Nat}

def read (O : @Observations D) (δ : TyEnv n) (codes : Codes δ) : (a : Ty n) → Code (a.denote δ)
  | .param i => codes i
  | .bool => fun x => .node x .zero .zero
  | .nat => .nat
  | .prod a b => fun x => .prod (read O δ codes a x.1) (read O δ codes b x.2)
  | .list a => .list (read O δ codes a)
  | .arr .. => fun _ => .zero
  | .named c ν σ => O.named c ν (fun i => (σ i).denote δ) (fun i => read O δ codes (σ i))

/-- Reading through depth k needs only parameter and name observations
through depth k. Every recursive nominal step will consume at least one bit. -/
def Same (k : Nat) {α : Type} (a b : α → Bits) : Prop :=
  ∀ x p, p.length ≤ k → a x p = b x p

def Agree (k : Nat) (O Q : @Observations D) : Prop :=
  ∀ c ν δ xs ys, (∀ j, Same k (xs j) (ys j)) → Same k (O.named c ν δ xs) (Q.named c ν δ ys)

end Silmaril.Logic.Lem.Datatype.Adapter.Coverage
