module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms
public import Silmaril.Logic.Lem.Library.Boolean.Thms

@[expose] public section

/-! # Native terms for resolved Lem Boolean primitives -/

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean

open Library.Boolean (Binary Op world)
open Isabelle.HOL.Native (andTerm ifTerm)
open HOLLight (Tm Carrier)

universe u

/-- Exactly the six Bool operations. Equivalence abbreviates Boolean
equality and xor expands the inline Lem definition. -/
def binary (b : Binary) (p q : Tm) : Tm :=
  match b with
  | .conj => andTerm p q
  | .disj => .disj p q
  | .imp => .imp p q
  | .equiv => .equal .bool p q
  | .xor => .neg (.equal .bool p q)

def primitive : Op → Tm
  | .neg => .lam .bool (.neg (.bvar 0))
  | .bin b => .lam .bool (.lam .bool (binary b (.bvar 1) (.bvar 0)))

def conditional (A : HOLLight.Ty) : Tm :=
  .lam .bool (.lam A (.lam A (ifTerm A (.bvar 2) (.bvar 1) (.bvar 0))))

/-- The canonical identity, including the scheme. Neither spelling nor
a backend directive serves as a semantic assumption. -/
def ref {n : Nat} (o : Op) : Core.Ref world.frag n :=
  ⟨⟨0, o.ty⟩, .inr (.op o), Fin.elim0⟩

end Silmaril.Logic.Lem.ToIsabelle.Boolean
