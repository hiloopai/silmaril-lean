module

public import Silmaril.Logic.Lem.Datatype.Template.Defs
public import Silmaril.Logic.Lem.Numeric.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Template

/-! # Specialization and independence of fresh type names -/

public section
namespace Silmaril.Logic.Lem.Datatype.Template

open Core
variable {n l m k : Nat}

theorem denote_eq {old : List TypeCtor} {I J : TypeModel} (e : Agrees old I J)
    (ν : Sizes l) (δ : TyEnv n) (t : Template n l) (safe : t.Uses old) :
    @Ty.denote _ I δ (t.erase ν) = @Ty.denote _ J δ (t.erase ν) :=
  Proofs.denote_eq e ν δ t safe

theorem param?_eq {t : Template n l} {i : Fin n} (h : t.param? = some i) : t = .param i := by
  cases t <;> simp_all [param?]

end Silmaril.Logic.Lem.Datatype.Template
