module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Literals.Meaning

/-! # Installed scalar carriers and the unique original numeral dictionary -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals
open Core Elaboration
open Classes.Adapter (numeralClass conversion dictionaries)

variable {w : World} {ns : Namespace} {base : TypeModel} {hd : w.types = Library.Scalar.types base}
  {lib : Library.Adapter.Imports base w hd} {ctx : Classes.Adapter.Context} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {δ : TyEnv ps.length}
  {ρ : @Env _ _ (Library.Scalar.types base) δ Γ}

variable {M : @Model (Library.Scalar.types base) w.frag}

theorem Selects.unique {v v'} (h : Selects ctx M ls δ ρ a v) (h' : Selects ctx M ls δ ρ a v') :
    v = v' :=
  Proofs.unique h h'

theorem converted_eq {k} {u : Term w.frag Γ a} (h : Classes.Adapter.Converted ctx ns lib (dictionaries ls Γ) k u)
    (δ : TyEnv ps.length) (ρ : @Env _ _ (Library.Scalar.types base) δ Γ) :
    letI := Library.Scalar.types base
    M.reduct (embed lib) = Library.Scalar.model base → M.reduct w.data = Data.model →
      u.eval M δ ρ = numeral k δ ρ (available M h δ ρ) :=
  Proofs.number h δ ρ

theorem realizes_model (δ : TyEnv ps.length) :
    letI := Library.Scalar.types base
    M.reduct (embed lib) = Library.Scalar.model base → M.reduct w.data = Data.model →
      Realizes (X := Form lib ctx ns ps) M δ code ready (meaning M δ) :=
  Proofs.realizes_model δ

theorem realizes (on : w.rules.isSome) (δ : TyEnv ps.length) :
    letI := Library.Scalar.types base
    Realizes (X := Form lib ctx ns ps) (w.runtimeAt hd) δ code ready (meaning (w.runtimeAt hd) δ) :=
  Proofs.realizes on δ

theorem licensed {r : Rules} {target D} (hr : w.rules = some r)
    (scalar : (Library.Adapter.rules target base).Included r)
    (cls : Component (Classes.Adapter.rules target) r D)
    (hc : ctx = (Classes.Adapter.inventory (cls.readNotes hr) ns).context) :
    Licensed w ns (X := Form lib ctx ns ps) code ready :=
  Proofs.licensed hr scalar cls hc

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals
