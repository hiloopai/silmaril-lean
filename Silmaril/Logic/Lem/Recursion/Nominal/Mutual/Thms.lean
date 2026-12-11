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

variable {F : Fragment} (b : Code F a) (M : @Model I F) (h : a.G.Realizes I)

theorem Code.equations : b.Equations δ M h Collect.standard (b.run δ M h) :=
  Proofs.equations δ b M h

theorem Code.unique (f : a.Table (I := I) δ) (eq : b.Equations δ M h Collect.standard f) :
    f = b.run δ M h :=
  Proofs.unique δ f b M h eq

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
