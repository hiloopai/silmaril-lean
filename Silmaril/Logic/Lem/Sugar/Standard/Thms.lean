module

public import Silmaril.Logic.Lem.Sugar.Standard.Defs
public import Silmaril.Logic.Lem.Standard.Thms

/-! # The original source rules with additional unnamed symbols -/

public section
namespace Silmaril.Logic.Lem.Sugar.Standard
open Core Elaboration

/-- In particular, `Adapter.origin_of_governed` and `Meaning.transport`
apply to incomplete cases, including in later files. -/
theorem governed {t} (p : Lem.Standard.Prepared t) (b : (D : TypeModel) → Basis D) :
    Adapter.Governed p.sugar (rules p b) := p.governsSugar

end Silmaril.Logic.Lem.Sugar.Standard
