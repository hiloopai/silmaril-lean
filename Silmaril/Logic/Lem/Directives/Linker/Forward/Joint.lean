module

public import Silmaril.Logic.Lem.Directives.Linker.Forward.Thms
public import Silmaril.Logic.Lem.CrossTarget.Private.Thms

/-! # An OCaml-only ordinary definition before the selected implementations

Reuse the common paired checks. Only a vacant reserved name with a
checked equation on each side can use the additional typing rule.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Forward
open Elaboration
open CrossTarget (Spine)
attribute [local instance] CrossTarget.Private.profileEq
variable {t : Surface.Target} {ss : Sources}

namespace Alternative

def inventory {d : Spine t ss} {path l} (a : Inactive.Site d path l) :=
  CrossTarget.Private.visible d a.world a.rules a.scope.visible

/-- An ordinary binding can use the declared dictionaries. Check it in
the real preceding world, with no additional constants or foreign slots. -/
structure Body (d : Spine t ss) (path : Key) (x : String) (l : Surface.Span) (rhs : Surface.Expr) where
  rule : Equation d (path ++ [x])
  atBody : Inactive.Site d path l
  localName : atBody.scope.visible.values.lookup x = some (path ++ [x])
  earlier : CrossTarget.Private.preceding atBody.scope (site d rule.origin.index).decl.span
  absent : atBody.world.vacant (path ++ [x])
  frozen : (inventory atBody).specs.lookup (path ++ [x]) = some (rule.origin.spec.sig.params, rule.qualified)
  clear : TupleShape.clear rule.qualified.plain.body
  term : Core.Term atBody.world.frag rule.qualified.ctx rule.qualified.plain.body
  lowers : ∃ c, Classes.Adapter.ChildOf atBody.scope.visible rule.origin.spec.sig.params
    (Classes.Adapter.slots rule.qualified) rhs.val term c ∧ c.Lowered (w := atBody.world)

def check {keys} (b : Linked t ss keys) (path : Key) (x : String) (l : Surface.Span) (rhs : Surface.Expr) :
    Check (Body b.spine path x l rhs) := do
  let k := path ++ [x]
  if member : k ∈ keys then
    let rule := b.equation k member
    let q := rule.qualified
    let ps := rule.origin.spec.sig.params
    let a ← Inactive.locate b.spine path l
    let ns := a.scope.visible
    if ok : ns.values.lookup x = some k ∧ CrossTarget.Private.preceding a.scope (site b.spine rule.origin.index).decl.span ∧
        a.world.vacant k ∧ (inventory a).specs.lookup k = some (ps, q) ∧ TupleShape.clear q.plain.body then
      let go := synthGroup a.world (b.spine.hooks.runGroup a.world a.rules a.types) ns
      let ⟨⟨(u,c), hu, hc⟩⟩ ← (Classes.Adapter.checkChild (fun p => go p 512)
        (inventory a).context ps (Classes.Adapter.slots q) rhs q.ctx q.plain.body none).map ULift.up
      return ⟨rule, a, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2, u, c, hu, hc⟩
    else reject l "expected a vacant unambiguous preceding forward val"
  else reject l "missing forward val"

/-- The term survives transport without installing a private symbol. -/
theorem Body.stable {d : Spine t ss} {path x l rhs} (a : Body d path x l rhs) :
    letI := a.atBody.world.types
    ∃ e : Extension a.atBody.world d.world, ∀ δ ρ,
      (a.term.map e.hom).eval (d.world.runtimeAt e.types_eq) δ ρ = a.term.eval a.atBody.world.runtime δ ρ := by
  obtain ⟨e⟩ := a.atBody.extensions.2
  exact ⟨e, fun δ ρ => by simp only [Core.Term.eval_map, e.runtime_reduct]⟩

def tables? (w v : World) (as bs : List (Key × Classes.Profile)) :
    Option (PLift (as = bs ∧ Nonempty (CrossTarget.Factories.Table w v as))) := do
  if h : as = bs then
    let ⟨xs, hx⟩ ← Classes.Adapter.load w as
    let ⟨ys, hy⟩ ← Classes.Adapter.load v bs
    return ⟨h, CrossTarget.Factories.aligned (xs := xs) (ys := ys) hx (by rw [h]; exact hy)⟩
  else none

structure Pair (h : Spine .hol ss) (i : Spine .isabelle ss) (path : Key) (l : Surface.Span)
    (b : Surface.Binding Surface.Expr) where
  x : Surface.Name
  rhs : Surface.Expr
  original : bindingRhs b = some (x,rhs)
  hol : Body h path x.val l rhs
  isa : Body i path x.val l rhs
  scheme : hol.rule.qualified = isa.rule.qualified
  scope : CrossTarget.sameScope hol.atBody.scope.visible isa.atBody.scope.visible
  order : (inventory hol.atBody).context.factories = (inventory isa.atBody).context.factories
  factories : Nonempty (CrossTarget.Factories.Table hol.atBody.world isa.atBody.world (inventory hol.atBody).context.factories)

theorem Pair.atSource {h : Spine .hol ss} {i : Spine .isabelle ss} {path l b} (p : Pair h i path l b)
    (src : (path, ⟨l, .value (.plain (.only [.ocaml]) b)⟩) ∈ CrossTarget.declarations h.source.inputs) :
    p.hol.atBody.scope.remaining.head? = some ⟨l, .value (.plain (.only [.ocaml]) b)⟩ ∧
    p.isa.atBody.scope.remaining.head? = some ⟨l, .value (.plain (.only [.ocaml]) b)⟩ :=
  ⟨p.hol.atBody.atSource src, p.isa.atBody.atSource (h.inputs_eq i ▸ src)⟩

end Alternative

variable {ks js} (h : Linked .hol ss ks) (i : Linked .isabelle ss js)

def Pending : Key × Surface.Decl → Prop
  | (path, ⟨l, .value (.plain (.only [.ocaml]) b)⟩) => Nonempty (Alternative.Pair h.spine i.spine path l b)
  | _ => False

def checkPending : (p : Key × Surface.Decl) → Option (PLift (Pending h i p))
  | (path, ⟨l, .value (.plain (.only [.ocaml]) b)⟩) =>
    match e : bindingRhs b with
    | none => none
    | some (x,rhs) =>
      (Alternative.check h path x.val l rhs).toOption.bind fun a =>
      (Alternative.check i path x.val l rhs).toOption.bind fun c => do
      if eq : a.rule.qualified = c.rule.qualified ∧ CrossTarget.sameScope a.atBody.scope.visible c.atBody.scope.visible then
        let ⟨order, both⟩ ← Alternative.tables? a.atBody.world c.atBody.world
          (Alternative.inventory a.atBody).context.factories (Alternative.inventory c.atBody).context.factories
        return ⟨⟨x, rhs, e, a, c, eq.1, eq.2, order, both⟩⟩
      else none
  | _ => none

/-- Manual selection and final instance checks are unchanged. Only a
checked original OCaml binding on a reserved key can add coverage. -/
structure Joint : Prop extends Spine.SelectionChecks h.spine i.spine true where
  order : h.spine.finalInventory.context.factories = i.spine.finalInventory.context.factories
  factories : Nonempty (CrossTarget.Factories.Table h.spine.world i.spine.world h.spine.finalInventory.context.factories)
  coverage : ∀ p ∈ CrossTarget.declarations h.spine.source.inputs, Spine.Accounted h.spine i.spine p ∨ Pending h i p

/-- Without the additional typed alternatives, this is precisely the
existing strict manual policy. -/
theorem joint_iff_strict (no : ∀ p ∈ CrossTarget.declarations h.spine.source.inputs, ¬ Pending h i p) :
    Joint h i ↔ Spine.Strict h.spine i.spine true :=
  ⟨fun a => ⟨a.toSelectionChecks, a.order, a.factories, fun p m => (a.coverage p m).resolve_right (no p m)⟩,
   fun a => ⟨a.toSelectionChecks, a.instances, a.factories, fun p m => .inl (a.coverage p m)⟩⟩

def checkJoint : Check (PLift (Joint h i)) := do
  let cover (p) : Check (PLift (Spine.Accounted h.spine i.spine p ∨ Pending h i p)) :=
    match h.spine.checkAccounted i.spine p with
    | .ok old => .ok ⟨.inl old.down⟩
    | .error e => match checkPending h i p with
      | none => .error e
      | some new => .ok ⟨.inr new.down⟩
  let v ← h.spine.checkSelections i.spine true fun _ => CrossTarget.checkAll cover (CrossTarget.declarations h.spine.source.inputs)
  let some ⟨order, both⟩ := Alternative.tables? h.spine.world i.spine.world
    h.spine.finalInventory.context.factories i.spine.finalInventory.context.factories
    | reject default "invalid or different final factory tables"
  return ⟨⟨v.property, order, both, v.val.down⟩⟩

end Silmaril.Logic.Lem.Directives.Linker.Forward
