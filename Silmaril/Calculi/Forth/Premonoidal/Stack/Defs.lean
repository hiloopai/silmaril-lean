module

public import Silmaril.Calculi.Forth.Typed.Model

/-! # Cutting a well-shaped stack at a typed prefix -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal
open Typed

namespace Data
variable {A P T : Type} {S : Spec A P T} {t : T} {i s : Shape T}

def empty : Stack S [] := ⟨[], .nil⟩

def cons (a : {x // S.cell t x}) (xs : Stack S i) : Stack S (t :: i) :=
  ⟨a.val :: xs.val, .cons a.property xs.property⟩

def append : {i : Shape T} → Stack S i → Stack S s → Stack S (i ++ s)
  | [], _, ys => ys
  | _ :: _, xs, ys => cons xs.pop.1 (append xs.pop.2 ys)

/-- Suffix first in the product, prefix first on the Forth stack. -/
def cut : (i s : Shape T) → Stack S (i ++ s) → Stack S s × Stack S i
  | [], _, xs => (xs, empty)
  | _ :: i, s, xs =>
    let (ys, zs) := cut i s xs.pop.2
    (ys, cons xs.pop.1 zs)

end Data
end Silmaril.Calculi.Forth.Premonoidal
