module

public import Silmaril.Logic.Lem.Datatype.Template.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Template

/-! # Specialization and independence of fresh type names -/

public section
namespace Silmaril.Logic.Lem.Datatype.Template

open Core
variable {n l m k : Nat}

theorem type_subst (t : Template n l) (σ : Fin n → Template m k)
    (τ : Fin l → NumExpr k) (ν : Sizes k) :
    (t.subst σ τ).type ν =
      (t.type (fun i => (τ i).eval ν)).subst (fun i => (σ i).type ν) := by
  induction t <;> simp only [subst, type, Ty.subst, Ty.specialize, NumExpr.eval_subst, *]

theorem denote_eq {old : List TypeCtor} {I J : TypeModel} (e : Agrees old I J)
    (ν : Sizes l) (δ : TyEnv n) (t : Template n l) (safe : t.Uses old) :
    @Ty.denote _ I δ (t.type ν) = @Ty.denote _ J δ (t.type ν) :=
  Proofs.denote_eq e ν δ t safe

theorem param?_eq {t : Template n l} {i : Fin n} (h : t.param? = some i) : t = .param i := by
  cases t <;> simp_all [param?]

end Silmaril.Logic.Lem.Datatype.Template
