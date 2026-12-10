module

public import Silmaril.Logic.Lem.Sugar.Adapter.Thms
import Silmaril.Logic.Lem.Sugar.Adapter.Hints
import Silmaril.Logic.Lem.Elaboration.Code.Claims

/-! # Dispatch through the common recursive file checker -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core Pattern
open Elaboration (World Namespace Rules Hooks)

variable {target : Surface.Target} {p : Profile} {r : Rules}

def check (p : Profile) (w : World) (k : Kit w.frame p.views) (ns : Namespace) (ps : List String)
    (go : Elaboration.Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) (h : handles src.val = true) (ty : Option (Ty ps.length)) :
    Result (Checked p w ns ps ls Γ src.val) := do
  let _ := w.types
  let _ := k.observations
  let R := p.config w.frame ns ps k
  let ty := ty <|> literalHint w ns ps ls Γ src
  let element := match ty with
    | some (.list a) => some a
    | _ => ty.bind R.sets.element?
  let inputs := (Elaboration.claimBinderTypes w ns ps ls src).getD
    (binderTypes w ns ps ls Γ src element ty (fun path => (R.monad? path).map Source.MonadInfo.t))
  let ⟨a, e, he⟩ ← Source.synthWith R (Source.linkedRecur w ns ps go)
    (p.hints ns ps src) inputs (locals ls Γ) src.span ty src.val
  let u := e.lower R.library
  return ⟨a, restore u, by
    obtain ⟨cs, hc, hs⟩ := premises he
    exact ⟨cs, ⟨h, k, e, hs, cast_heq _ _⟩, hc⟩⟩

def Checked.link {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {src : Surface.ExprNode} (res : Checked p w ns ps ls Γ src)
    (incl : (rules target p).Included r) (policy : w.rules = some r) :
    Elaboration.Synth w ns ps ls Γ src :=
  let ⟨a, t, proof⟩ := res
  ⟨a, t, by
    obtain ⟨cs, step, valid⟩ := proof
    exact (Elaboration.Checked.adaptStep t cs policy (incl.2.2.2 _ _ _ _ _ _ _ _ _ step) valid).lowers⟩

/-- An unconstrained native list can generalize. Leave it to the surrounding
inference engine when the entire list is already in its fragment. -/
def expression (incl : (rules target p).Included r) (w : World) (policy : w.rules = some r)
    (kit : Option (Kit w.frame p.views)) : Elaboration.ExpressionHook w :=
  fun ns ps go ls Γ src ty =>
    if h : handles src.val then
      if (src.val matches .list _) && ty.isNone && (Elaboration.resolveExpr w ns 256 ls src).isSome
      then none
      else some do
        let some k := kit | Elaboration.reject src.span "missing certified expression primitives"
        let v ← check p w k ns ps go ls Γ src h ty
        return v.link incl policy
    else match src with
      | ⟨_, .letIn b body⟩ =>
        match eq : Elaboration.bindingRhs b with
        | none => none
        | some (x, rhs) => (localHint w ns ps ls Γ b body ty).map fun a => do
          let ⟨a, u, hu⟩ ← go ls Γ rhs (some a)
          let ⟨b, v, hv⟩ ← go (x.val :: ls) (Γ.push a) body ty
          return ⟨b, u.letIn v, .letIn eq hu hv⟩
      | _ => none

def hooks {I : TypeModel} (incl : (rules target p).Included r)
    (provider : (w : World) → w.rules = some r → w.types = I → Option (Kit w.frame p.views)) :
    Hooks (some r) I where
  expression w hr hi := expression incl w hr (provider w hr hi)

end Silmaril.Logic.Lem.Sugar.Adapter
