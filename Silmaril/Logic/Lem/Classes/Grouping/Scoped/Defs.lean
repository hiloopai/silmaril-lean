module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read
public import Silmaril.Logic.Lem.Reconstruction.Shape.Read

/-! # Check the local scope and every argument of an indexed class call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped
open Core Lem.Reconstruction Lem.Reconstruction.Expression
open Classes.Reconstruction
open Elaboration (World Namespace)
open Elaboration.Shape (Locals)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps : List String}

/-- Applicable to the original indexed reader as well. Keep the
ordered groupings of the actual specialization and the result. -/
def indexed : Shape.Rule (Indexed.Form w ctx ns ps)
  | _, _, _, .call c, root, children =>
    root.2 = c.inst.result ∧ (∀ i, (children i).1 = root.1) ∧
      List.ofFn (fun i => (children i).2.val) = c.domains

def indexedPlan : Shape.Plan (indexed (w := w) (ctx := ctx) (ns := ns) (ps := ps))
  | _, _, _, .call c, (δ, k) => do
    let ks ← collect fun i : Fin c.args.length => do
      Elaboration.Shape.keyAt (c.operands.domain i) (← c.domains[i.val]?)
    if ok : k = c.inst.result ∧ List.ofFn (fun i => (ks i).val) = c.domains then
      return ⟨fun i => (δ, ks i), ok.1, fun _ => rfl, ok.2⟩
    else none

/-- Reuse the same indexed form, recording the environment that
licensed its operands. The shape pass must recover that environment. -/
def Form (w : World) (ctx : Adapter.Context) (ns : Namespace) (ps : List String) : Forms ps :=
  fun q {_} qs => Indexed.Form w ctx ns ps q qs × Locals q.ctx

def forget : (Form w ctx ns ps).Map (Indexed.Form w ctx ns ps) := fun t => t.1

def code : Handler (Form w ctx ns ps) (Site.Code w.frag) := Indexed.code.pull forget

def meaning {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) :
    Handler (Form w ctx ns ps) (Site.Value δ) :=
  Handler.pull forget (Indexed.meaning M δ)

def ready : Condition (Form w ctx ns ps) w.frag
  | _, _, _, (.call (ls := ls) (Γ := Γ) (b := b) c, δ), _ =>
    Adapter.Domains (Adapter.Inputs w ctx ns ps ls Γ) δ (c.ref.scheme.body.subst c.ref.args) c.args c.domains b

def rule : Shape.Rule (Form w ctx ns ps) :=
  fun op root children => op.2 = root.1 ∧ indexed op.1 root children

def plan : Shape.Plan (rule (w := w) (ctx := ctx) (ns := ns) (ps := ps)) :=
  fun op root => do
    if same : ∀ i, op.2 i = root.1 i then
      let ⟨children, h⟩ ← indexedPlan op.1 root
      return ⟨children, funext same, h⟩
    else none

def proposer (w : World) (ctx : Adapter.Context) (ns : Namespace) (fuel := 128) :
    Shape.At w (X := Form w ctx ns ps) code ready
  | ⟨ls, Γ, .app f x, _⟩, δ, t => do
    let some u := Indexed.candidate? (ps := ps) (ls := ls) w ctx ns fuel δ f x t | none
    return ⟨u.call.args.length, u.call.operands.sites ls Γ, (.call u.call, δ), u.children, u.emits, u.seen⟩
  | _, _, _ => none

end Silmaril.Logic.Lem.Classes.Grouping.Scoped
