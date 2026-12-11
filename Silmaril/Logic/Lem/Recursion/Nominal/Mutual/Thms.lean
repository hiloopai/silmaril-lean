module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Equations

/-! # Unique simultaneous equations on the actual nominal carriers -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Datatype
variable {a : Family} {s : Field a.H} {I : TypeModel} (δ : TyEnv 0)

/-- Mapping results through a field and then applying the parameters
is equivalent to traversing the original children. -/
theorem Read.mapped (f : a.Table (I := I) δ) (r : Read a s) (x : Val δ (s.type Fin.elim0)) :
    r.folded δ (Field.mapChildren Fin.elim0 δ f s x) = r.value δ Collect.standard f x :=
  Proofs.mapped δ f r x

/-- Applying a fresh local in the residual reads the designated child
at the supplied parameters, even when they differ from the caller's. -/
theorem Local.invoke {i : a.Id} {c : a.G.Tag i} (f : a.Table (I := I) δ) (xs : Inputs (I := I) δ a i c)
    (current next : a.Args (I := I) δ) (j : a.G.Slot i c) (r : Read a (a.G.field i c j)) :
    Curried.uncurry δ a.pre.get r.yields
      (Local.value δ xs current (fun k q => q.value δ Collect.standard f (xs k)) (.call j r)) next =
      r.value δ Collect.standard f (xs j) next :=
  Curried.uncurry_curry δ a.pre.get r.yields _ next

variable {F : Fragment} (b : Code F a) (M : @Model I F) (h : a.G.Realizes I)

theorem Code.equations : b.Equations δ M h Collect.standard (b.run δ M h) :=
  Proofs.equations δ b M h

theorem Code.unique (f : a.Table (I := I) δ) (eq : b.Equations δ M h Collect.standard f) :
    f = b.run δ M h :=
  Proofs.unique δ f b M h eq

/-- Only strict children of this constructor can affect the recursive
part of its equation. Agreement includes all parameter values. -/
theorem Code.local_on (f g : a.Table (I := I) δ) (i : a.Id) (c : a.G.Tag i) (xs : Inputs (I := I) δ a i c)
    (eq : ∀ k y, Child h Fin.elim0 δ ⟨k, y⟩ ⟨i, h.make Fin.elim0 δ i c xs⟩ → f k y = g k y)
    (vs : a.Args (I := I) δ) :
    (b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard f (xs j)) =
      (b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard g (xs j)) :=
  Proofs.local_on δ f b M h g i c xs eq vs

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
