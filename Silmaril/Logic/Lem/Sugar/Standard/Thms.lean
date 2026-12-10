module

public import Silmaril.Logic.Lem.Sugar.Standard.Defs
public import Silmaril.Logic.Lem.Standard.Thms

/-! # The original source rules with additional unnamed symbols -/

public section
namespace Silmaril.Logic.Lem.Sugar.Standard
open Core Elaboration

/-- Adjoining unnamed primitives leaves the expression and premise rules unchanged. -/
theorem governed_extendBasis {r : Rules} {a : Adapter.Profile} (b : (D : TypeModel) → Basis D)
    (h : Adapter.Governed a r) : Adapter.Governed a (extendBasis b r) := h

/-- In particular, `Adapter.origin_of_governed` and `Meaning.transport`
apply to incomplete cases, including in later files. -/
theorem governed {t} (p : Lem.Standard.Prepared t) (b : (D : TypeModel) → Basis D) :
    Adapter.Governed p.sugar (rules p b) := governed_extendBasis b p.governsSugar

end Silmaril.Logic.Lem.Sugar.Standard
