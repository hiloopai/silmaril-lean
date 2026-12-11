module

public import Silmaril.Logic.Lem.Sugar.Adapter.Thms
public import Silmaril.Logic.Lem.Sugar.Adapter.Hints
import all Silmaril.Logic.Lem.Sugar.Adapter.Keys
import Silmaril.Logic.Lem.Elaboration.Code.Claims

/-! # Dispatch through the common recursive file checker -/

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter
open Core Pattern
open Elaboration (World Namespace Rules Hooks)

variable {target : Surface.Target} {p : Profile} {r : Rules}

private def checkWith (p : Profile) (w : World) (k : Kit w.frame p.views) (ns : Namespace) (ps : List String)
    (go : Elaboration.Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) (h : handles src.val = true) (ty : Option (Ty ps.length))
    (ctx : Option (Linker.Keys.Context w ns ps)) :
    Result (Checked p w ns ps ls Γ src.val) := do
  let _ := w.types
  let _ := k.observations
  let R := p.config w.frame ns ps k
  let ty := ty <|> literalHint w ns ps ls Γ src
  let element := match ty with
    | some (.list a) => some a
    | _ => ty.bind R.sets.element?
  let inputs := (Elaboration.claimBinderTypes w ns ps ls src).getD
    (binderTypes w ns ps ls Γ src element ty (fun path => (R.monad? path).map Source.MonadInfo.t) p.records?)
  let hints := p.hints ns ps src
  let ⟨a, e, he⟩ ← match ctx with
    | none => Source.synthWith R (Source.linkedRecur w ns ps go) hints inputs (locals ls Γ) src.span ty src.val
    | some c =>
      let key := match src.val with
        | .list _ | .comprehension true .. => Linker.Keys.element c.expected
        | .set _ | .comprehension false .. => c.expected.bind R.sets.element?
        | .doBlock .. => c.expected
        | _ => none
      Source.synthScoped R (scopedChildren R) {c with expected := key} hints inputs (locals ls Γ) src.span ty src.val
  let u := e.lower R.library
  return ⟨a, restore u, by
    obtain ⟨cs, hc, hs⟩ := premises he
    exact ⟨cs, ⟨h, k, e, hs, cast_heq _ _⟩, hc⟩⟩

def check (p : Profile) (w : World) (k : Kit w.frame p.views) (ns : Namespace) (ps : List String)
    (go : Elaboration.Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (src : Surface.Expr) (h : handles src.val = true) (ty : Option (Ty ps.length)) :
    Result (Checked p w ns ps ls Γ src.val) :=
  checkWith p w k ns ps go ls Γ src h ty none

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
    else if ty.isNone && (src.val matches .cons ..) then
      (consHint w ns ps ls Γ src).map fun a => go ls Γ src (some a)
    else if ty.isNone && (src.val matches .lambda ..) then
      (fieldArrow w ns ps ls Γ src p.records?).map fun a => go ls Γ src (some a)
    else match src with
      | ⟨_, .letIn b body⟩ =>
        match eq : Elaboration.bindingRhs b with
        | none => none
        | some (x, rhs) => (localHint w ns ps ls Γ b body ty p.records?).map fun a => do
          let ⟨a, u, hu⟩ ← go ls Γ rhs (some a)
          let ⟨b, v, hv⟩ ← go (x.val :: ls) (Γ.push a) body ty
          return ⟨b, u.letIn v, .letIn eq hu hv⟩
      | _ => none

/-- Keep checked input keys in the actual pattern scopes. A local
collection or record initializer is checked before its name can shadow a slot. -/
def expressionGroup (incl : (rules target p).Included r) (w : World) (policy : w.rules = some r)
    (kit : Option (Kit w.frame p.views)) : Elaboration.GroupExpressionHook w :=
  fun ns ps go ls Γ δ src ty group =>
    let grouped := group.any fun k => !TupleShape.clear k
    if h : handles src.val && (grouped ||
        (src.val matches .quant .. | .comprehension .. | .doBlock .. | .set (_ :: _ :: _))) then some do
      let some k := kit | Elaboration.reject src.span "missing certified expression primitives"
      let v ← checkWith p w k ns ps go.plain ls Γ src (Bool.and_eq_true_iff.mp h).1 ty
        (some ⟨go, ls, Γ, δ, group⟩)
      let u := v.link incl policy
      if group.isNone && (src.val matches .set _ | .comprehension ..) && !TupleShape.clear u.1 &&
          (u.2.shape (Elaboration.Shape.read (src.span.stop.offset + 1)) δ).isNone then
        Elaboration.reject src.span "unknown or conflicting collection element grouping"
      return u
    else if ty.isNone && (src.val matches .cons ..) then
      (consHint w ns ps ls Γ src).map fun a => go ls Γ δ src (some a) group
    else if ty.isNone && (src.val matches .lambda ..) then
      (fieldArrow w ns ps ls Γ src p.records?).map fun a => go ls Γ δ src (some a) group
    else match src with
      | ⟨_, .letIn b body⟩ =>
        match eq : Elaboration.bindingRhs b with
        | none => none
        | some (x, rhs) => (localHint w ns ps ls Γ b body ty p.records?).map fun a => do
          let ⟨a, u⟩ ← go ls Γ δ rhs (some a) none
          let key := (u.shape (Elaboration.Shape.read (rhs.span.stop.offset + 1)) δ).map Subtype.val
          let ⟨b, v⟩ ← go (x.val :: ls) (Γ.push a) (δ.push a key) body ty group
          return ⟨b, u.term.letIn v.term, .letIn eq u.lowers v.lowers⟩
      | _ => none

def hooks {I : TypeModel} (incl : (rules target p).Included r)
    (provider : (w : World) → w.rules = some r → w.types = I → Option (Kit w.frame p.views)) :
    Hooks (some r) I where
  propose w _ _ := proposeBinding p w
  expression w hr hi := expression incl w hr (provider w hr hi)
  expressionGroup w hr hi := expressionGroup incl w hr (provider w hr hi)

end Silmaril.Logic.Lem.Sugar.Adapter
