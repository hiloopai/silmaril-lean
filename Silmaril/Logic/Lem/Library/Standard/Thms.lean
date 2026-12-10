module

public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Library.Standard

/-! # Library equations under the unified Lem source policy -/

public section
namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration

variable {t : Surface.Target} (plan : Standard.Prepared t)

/-- This covers the numeric component's bit rule as well. Its equation
coincides with the library's on the prepared scalar carriers. -/
theorem standardLiteral {node} (lit : reserved node = true) :
    GovernedLiteral plan.rules plan.types node :=
  Proofs.standardLiteral plan lit

theorem checkedStandardLiteral {w : World} (hr : w.rules = some plan.rules) (hd : w.types = plan.types)
    {ns ps ls Γ node a} (u : Checked w ns ps ls Γ node a) (lit : reserved node = true) :
    Literal (w.runtimeAt (hd.trans plan.scalars.eq_types.symm)) Γ node a u.term :=
  checkedLiteralIn hr (hd.trans plan.scalars.eq_types.symm) u lit (standardLiteral plan lit)

/-- Recover the native equation of a primitive import, including through
a public re-export. The job must publish a value immediately. -/
theorem standardShallow {ss path s span x ascii ty} {e : Symbol} (d : Standard.Linked t ss)
    (job : Job.install s ⟨span, .spec x ascii ty⟩ e.publication ∈ d.development.files.jobs)
    (owner : s.key e.name = e.key) (u : Shallow.Value d.development path e.scheme)
    (key : u.key = e.key) (δ : TyEnv e.scheme.arity) :
    cast (congrArg (fun T => @Val _ T δ e.scheme.body) d.prepared.scalars.eq_types.symm)
      (u.apply δ) = e.meaning d.prepared.types δ :=
  Symbol.shallow_eq_at u key (d.external job owner).2 d.prepared.scalars.eq_types.symm δ

end Silmaril.Logic.Lem.Library.Adapter
