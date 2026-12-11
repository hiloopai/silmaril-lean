module

public import Silmaril.Logic.Lem.Sugar.Standard.Defs
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Standard.Grouping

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

/-- Whatever hook produced the Core term, a successful check of an
ambiguous do result at a requested key entails independent evidence
for exactly that key. -/
theorem doAgreement {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Shape.Locals Γ} {hook : GroupExpressionHook w} {fuel s m bs r hint key}
    {u : Synth w ns ps ls Γ (.doBlock m bs r)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨s,.doBlock m bs r⟩ hint (some key) = .ok u)
    (amb : ¬TupleShape.clear u.1) : Shape.Grouping w ns ps ls Γ δ (.doBlock m bs r) key :=
  Proofs.doAgreement ok amb

end Silmaril.Logic.Lem.Sugar.Standard
