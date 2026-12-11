module

public import Silmaril.Logic.Lem.Standard.Denotation.Source.Defs
public import Silmaril.Logic.Lem.Classes.Reconstruction.Body
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read

/-! # Reading a mixed source clause from the checked installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration CrossTarget.Scheduled Reconstruction.Expression

section
variable {w : World} {ns : Namespace} {ps : List String} {X : Forms ps}
  {code : Handler X (Reconstruction.Expression.Site.Code w.frag)} {ok : Condition X w.frag}

def Scoped.read? (reader : Read.Reader w ns code ok) (ls : List String) (e : Surface.ExprNode)
    {n l} {Γ : Ctx n l} {b : Ty n} (u : Term w.frag Γ b) :
    Option {r : Scoped w ns ps ls e X Γ b // r.meets code ok ∧ r.emit code = u} :=
  if h : n = ps.length ∧ l = ls.length then
    match n, l, h.1, h.2, Γ, b, u with
    | _, _, rfl, rfl, Γ, _, u => (reader ls Γ e u).map (fun a => ⟨.mk a.tree, a.meets, a.emits⟩)
  else none

end

variable {t ss} {d : CrossTarget.Spine t ss} {k} {a : Origin d k} (o : Original a)

open Classes.Reconstruction in
/-- Isolated references and applications whose dictionaries depend on
operand grouping. Both use the inventory of this installation. -/
abbrev Calls (x : Input a) : Forms x.params :=
  let s := a.site
  Forms.sum (Form s.before s.prior.context s.scope.visible x.params)
    (Indexed.Form s.before s.prior.context s.scope.visible x.params)

def Calls.code (x : Input a) : Handler (Calls x) (Reconstruction.Expression.Site.Code a.site.before.frag) :=
  Handler.sum Classes.Reconstruction.code Classes.Reconstruction.Indexed.code

def Calls.ready (x : Input a) : Condition (Calls x) a.site.before.frag :=
  Condition.sum Classes.Reconstruction.ready Classes.Reconstruction.Indexed.ready

def Calls.proposer (x : Input a) (depth := 128) :
    Read.Proposer a.site.before (Calls.code x) (Calls.ready x) :=
  let s := a.site
  (Classes.Reconstruction.proposer s.before s.prior.context s.scope.visible depth).sum
    (Classes.Reconstruction.Indexed.proposer s.before s.prior.context s.scope.visible depth)

/-- Combine independent source meanings without rerunning instance
selection when the candidate interpretation changes. -/
def withCalls (x : Input a) {X : Forms x.params} (μ : Meaning a.site.before X) :
    Meaning a.site.before (X.sum (Calls x)) :=
  fun M δ =>
    letI := M.types
    Handler.sum (μ M δ) (Handler.sum
      (Classes.Reconstruction.meaning M.terms δ) (Classes.Reconstruction.Indexed.meaning M.terms δ))

/-- Use the common term-guided reader to check an independent vocabulary
at the exact RHS of a scheduled job. Failure is inconclusive. -/
def readMixed? {X : Forms o.source.params} (code : Handler X (Reconstruction.Expression.Site.Code a.site.before.frag))
    (ok : Condition X a.site.before.frag) (ext : Read.Step a.site.before a.site.scope.visible code ok)
    (fuel := Read.depth o.source.rhs.val) :
    Option {r : Mixed o.source X // r.meets code ok ∧
      Classes.abstractArgs (a.q.domains Ty.param) (r.emit code) = o.body.term} := do
  if o.body.mixed then
    let some body := Classes.Reconstruction.openArgs? (a.q.domains Ty.param) o.body.term | none
    let reader := Read.read _ _ code ok ext fuel
    let r ← Scoped.read? reader (Classes.Adapter.slots a.q) o.source.rhs.val body.val
    return ⟨r.1, r.2.1, (congrArg (Classes.abstractArgs (a.q.domains Ty.param)) r.2.2).trans body.2⟩
  else none

end Silmaril.Logic.Lem.Standard.Denotation
