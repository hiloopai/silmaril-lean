module

public import Silmaril.Logic.Lem.CrossTarget.Private.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Private

/-! # A private type and prerequisite check at the original scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Private
open Elaboration
attribute [local instance] Elaboration.instDecidableEqSpan
variable {ss : Sources} {t : Surface.Target}

theorem anchors_mem {t reg w fs out v} (c : Files t reg w fs out v) {a : Anchor}
    (m : a ∈ anchors c) : a.job ∈ c.jobs ∧ Nonempty (Extension w a.world) ∧ Nonempty (Extension a.world v) :=
  Proofs.file_sites c m

/-- Propagate the known result type of a private foreign application
to its argument. The ordinary application rule checks both children,
including phantom-parameter method calls, with the linker's own hooks. -/
def givenForeign (d : Spine t ss) (w : World) (s : Scope) (k : Key) (fuel : Nat)
    (rhs : Surface.Expr) (hook : GroupExpressionHook (view d w s k fuel)) :
    GroupExpressionHook (view d w s k fuel) :=
  let foreign : Bool := match rhs.val with
    | .lambda _ ⟨_, .app ⟨_, .ident p⟩ _⟩ =>
      ((s.visible.resolve rhs.span (components p)).toOption).any
        (fun x => (foreignNames d w s k fuel x.val).isSome)
    | _ => false
  if !foreign then hook else fun ns ps go ls ctx keys e hint group =>
    let propagate : Bool := match e.val with
      | .app ⟨_, .ident p⟩ _ =>
        !ls.contains p.root.val && ((ns.resolve e.span (components p)).toOption).any
          (fun x => (foreignNames d w s k fuel x.val).isSome)
      | .tuple .. | .lambda .. => hint.isSome
      | _ => false
    if propagate then some (synthNodeKeys (view d w s k fuel) ns ps fuel go ls ctx keys e hint group)
    else hook ns ps go ls ctx keys e hint group

def checkTypedBody (d : Spine t ss) (w : World) (hr : w.rules = some d.policy) (hd : w.types = d.types)
    (ctx : Classes.Adapter.Context) (s : Scope) (k : Key) (ps : List String) (q : Classes.Qualified)
    (rhs : Surface.Expr) (fuel : Nat) : Check (PLift (TypedBody d w ctx s k ps q rhs fuel)) := do
  let some ⟨rs, h⟩ := Classes.Adapter.load w ctx.factories | reject rhs.span "invalid private instance table"
  let v := view d w s k fuel
  let go := fun params => synthGroup v (givenForeign d w s k fuel rhs (d.hooks.runGroup v hr hd)) s.visible params fuel
  let ⟨(u, c), ok⟩ ← Classes.Adapter.checkChild go ctx ps (Classes.Adapter.slots q) rhs q.ctx q.plain.body none
  return ⟨⟨rs, h⟩, u, c, ok⟩

/-- A cheap filter before rebuilding a candidate's post-installation scope. -/
def nearby (t : Surface.Target) (l : Surface.Span) : List Surface.Decl → Bool
  | [] => false
  | x :: xs => decide (x.span = l) || (!active t x.val && nearby t l xs)

def check (d : Spine t ss) (k : Key) (l : Surface.Span) (rhs : Surface.Expr) (fuel := 512) :
    Check (Body d k l rhs) := do
  let files := d.development.files
  let some ⟨a, ha⟩ := (anchors files).attach.find? fun a => nearby t l a.val.scope.remaining.tail
    | reject l "no preceding installation with an inactive suffix"
  let some ⟨s, reach⟩ := reach? t l a.resume a.scope.remaining.tail
    | reject l "cannot reconstruct the scope of the inactive alternative"
  let some ⟨b, hb⟩ := (fileSpecs files).attach.find? fun b => b.val.key == k
    | reject l "missing installed val for private alternative"
  if source : (atSpan d.source.inputs l).length = 1 ∧ b.key = k ∧ b.scope.path = s.path ∧
      preceding s b.span ∧ (atSpan d.source.inputs b.span).length = 1 then
    have vr : b.before.rules = some d.policy := (fileSpecs_mem files hb).2.1.elim fun e => e.rules_eq
    have br : a.world.rules = some d.policy := (anchors_mem files ha).2.1.elim fun e => e.rules_eq
    have hd : a.world.types = d.types := (anchors_mem files ha).2.1.elim fun e => e.types_eq
    let ns := b.scope.visible
    let specInfo := visible d b.before vr ns
    let ⟨v⟩ ← (Classes.Source.signatureIn ns (specInfo.constraints ns) fuel b.spec).map ULift.up
    let q := v.qualified
    if ok : TupleShape.clear v.sig.result ∧ profile a.world k = some (.value q.lower) ∧
        profile d.world k = some (.value q.lower) then
      let ctx := (visible d a.world br s.visible).context
      let ⟨⟨body⟩⟩ ← (checkTypedBody d a.world br hd ctx s k v.sig.params q rhs fuel).map ULift.up
      return ⟨a, ha, s, reach, source.1, b, hb, source.2.1, source.2.2.1, source.2.2.2.1,
        source.2.2.2.2, vr, br, v, ok.1, ok.2.1, ok.2.2, fuel, body⟩
    else reject l "private alternative requires the preceding and final symbol at the declared type"
  else reject l "ambiguous location or missing preceding local val"

/-- Compare the ordered canonical factories, including default status and
prerequisites. Equality of their bodies requires a separate check. -/
@[instance_reducible] def profileEq : DecidableEq Classes.Profile
  | ⟨c, q, f⟩, ⟨a, p, g⟩ => decidable_of_iff (c = a ∧ q = p ∧ f = g) (by simp)

attribute [local instance] profileEq

def Body.instances {d : Spine t ss} {k l rhs} (a : Body d k l rhs) :=
  (visible d a.anchor.world a.bodyRules a.scope.visible).context.factories

abbrev Pair (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key) (l : Surface.Span) (rhs : Surface.Expr) :=
  {p : Body h k l rhs × Body i k l rhs // p.1.spec.qualified = p.2.spec.qualified ∧
    sameScope p.1.scope.visible p.2.scope.visible ∧ p.1.instances = p.2.instances}

def checkPair (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key) (l : Surface.Span) (rhs : Surface.Expr) :
    Check (Pair h i k l rhs) := do
  let a ← (check h k l rhs).mapError fun e => {e with message := "HOL4: " ++ e.message}
  let b ← (check i k l rhs).mapError fun e => {e with message := "Isabelle/HOL: " ++ e.message}
  if eq : a.spec.qualified = b.spec.qualified ∧ sameScope a.scope.visible b.scope.visible ∧
      a.instances = b.instances then
    return ⟨(a, b), eq⟩
  else reject l "different private signatures, lexical scopes or instance tables"

end Silmaril.Logic.Lem.CrossTarget.Private
