module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Read
import Silmaril.Proofs.Logic.Lem.Sugar.Source.Meaning.Signed.Call

/-! # Exact lowering and independent interpretation of signed query applications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
open Core Elaboration Reconstruction.Expression Pattern.Source.Completion

variable {t : Surface.Target} (p : Lem.Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) (jobs : List Job) (file : String)
    (w : World) (ns : Namespace) (ps : List String)

theorem call_licensed : Licensed w ns (X := Form p inc jobs file w ns ps) code ready :=
  Proofs.licensed

/-- The selected factories and all written operands use the supplied
model. Only the primitive Data operations need their standard meanings. -/
theorem call_realizes {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length)
    (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form p inc jobs file w ns ps) M δ code ready (meaning M δ) :=
  Proofs.realizes M δ hd

noncomputable def value (δ : TyEnv ps.length) :
    Handler (forms p inc jobs file w ns ps) (@Site.Value ps w.types δ) :=
  Handler.sum (Scoped.meaning p inc w ns ps file δ) (meaning w.runtime δ)

theorem licensed : Licensed w ns (emit p inc jobs file w ns ps) (meets p inc jobs file w ns ps) :=
  Licensed.sum (Scoped.licensed p inc w ns ps file) (call_licensed p inc jobs file w ns ps)

theorem realizes (hr : w.rules = some r) (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (emit p inc jobs file w ns ps) (meets p inc jobs file w ns ps) (value p inc jobs file w ns ps δ) :=
  letI := w.types
  Realizes.sum (Scoped.realizes p inc w ns ps file δ)
    (call_realizes p inc jobs file w ns ps w.runtime δ (w.dataIncludes hr rfl).agrees)

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
