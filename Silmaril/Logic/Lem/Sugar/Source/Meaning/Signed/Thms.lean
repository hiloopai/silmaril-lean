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

/-- The complete recovered telescope is unchanged at the child site. -/
theorem Focus.keys_heq {jobs file w ns ps} {h : Header jobs file ns ps} {q : Site ps} (u : Focus w h q) :
    HEq u.keys u.scope.keys :=
  Proofs.keys_heq u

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

section
variable {fs : List Surface.File} (b : DevelopmentWith r p.types fs) (name : Key) (sig : Signature)

abbrev Certificate :=
  Read.Definition b name sig
    (fun ns => emit p inc b.files.jobs file b.world ns sig.params)
    (fun ns => meets p inc b.files.jobs file b.world ns sig.params)

variable {p inc file b name sig} (u : Certificate p inc file b name sig) (δ : TyEnv sig.params.length)

/-- Direct meaning in the linked carriers at any type assignment. -/
noncomputable def denote : @Val _ p.types δ sig.result :=
  letI := p.types
  let hd := b.files.extension.types_eq
  u.result.tree.denote (b.world.runtimeAt hd) δ
    (Read.Mixed.onTypes hd (value p inc b.files.jobs file b.world u.ns sig.params δ)) (fun i => i.elim0)

theorem denotes : u.value.apply δ = denote u δ :=
  let laws := Read.Mixed.constructorsAt b.world b.files.extension.types_eq b.files.extension.rules_eq
  u.denotes δ _ laws.1 laws.2 (Read.Mixed.realizes_onTypes rfl b.files.extension.types_eq
    (realizes p inc b.files.jobs file b.world u.ns sig.params b.files.extension.rules_eq δ))

end
end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
