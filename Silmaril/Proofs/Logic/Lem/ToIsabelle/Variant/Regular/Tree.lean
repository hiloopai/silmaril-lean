module

public import Silmaril.Logic.Lem.Datatype.Induction.Thms

namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Proofs

open Datatype
variable {H : Header} {G : Group H} {V W : H.Atom → Type}

public theorem identity {s : Field H} (x : G.Tree V s) :
    x.map (fun _ => id) = x := by
  induction x with
  | atom => rfl
  | node i c xs ih => exact congrArg (Group.Tree.node i c) (funext ih)
  | pair x y hx hy => exact congrArg₂ Group.Tree.pair hx hy
  | many n xs ih => exact congrArg (Group.Tree.many n) (funext ih)

public theorem compose {U : H.Atom → Type} (f : ∀ a, V a → W a) (g : ∀ a, W a → U a)
    {s : Field H} (x : G.Tree V s) :
    (x.map f).map g = x.map (fun a => g a ∘ f a) := by
  induction x with
  | atom => rfl
  | node i c xs ih => exact congrArg (Group.Tree.node i c) (funext ih)
  | pair x y hx hy => exact congrArg₂ Group.Tree.pair hx hy
  | many n xs ih => exact congrArg (Group.Tree.many n) (funext ih)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Proofs
