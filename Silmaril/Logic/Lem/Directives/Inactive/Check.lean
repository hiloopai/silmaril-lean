module

public import Silmaril.Logic.Lem.Directives.Inactive.Site

/-! # Private typing of target-specific inline definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target} {d : Spine t ss} {path : Key} {l : Surface.Span}

def Site.info (a : Site d path l) := Private.visible d a.world a.rules a.scope.visible

/-- A frozen class profile takes precedence over its dictionary-taking
runtime type. A fresh alternative needs a preceding local promise. -/
inductive Expected (a : Site d path l) (x : String) : Classes.Adapter.Spec → Prop where
  | declared {req} : a.info.spec a.scope x = some req → Expected a x req
  | overloaded {req} : a.info.spec a.scope x = none →
      a.info.original a.scope (a.scope.key x) = some req → Expected a x req
  | plain {s} : a.info.spec a.scope x = none → a.info.context.methods.lookup (a.scope.key x) = none →
      a.info.context.qualified.lookup (a.scope.key x) = none →
      profile a.world (a.scope.key x) = some (.value s) →
      Expected a x (inferredNames s.arity, ⟨s, []⟩)

def expected (a : Site d path l) (x : String) : Check {req // Expected a x req} :=
  let k := a.scope.key x
  match spec : a.info.spec a.scope x with
  | some req => .ok ⟨req, .declared spec⟩
  | none =>
    match orig : a.info.original a.scope k with
    | some req => .ok ⟨req, .overloaded spec orig⟩
    | none =>
      match p : profile a.world k with
      | some (.value s) =>
        match m : a.info.context.methods.lookup k, q : a.info.context.qualified.lookup k with
        | none, none => .ok ⟨(inferredNames s.arity, ⟨s, []⟩), .plain spec m q p⟩
        | _, _ => reject l "missing original overload scheme"
      | _ => reject l "inactive inline needs a preceding plain or qualified scheme"

/-- Private worlds have no inline cache. For a previously expandable
ordinary reference, check the symbol directly. This never bypasses a
class profile or reintroduces the hidden subject. -/
def priorReferences (a : Site d path l) (v : World) (hook : GroupExpressionHook v) :
    GroupExpressionHook v := fun ns ps go ls ctx keys e hint group =>
  match e with
  | ⟨span, .backend _⟩ => some (reject span "backend quotation in Lem inline")
  | ⟨span, .ident p⟩ =>
    let known := ((ns.resolve span (components p)).toOption).any fun key =>
      (a.world.inlineAt key.val).isSome && Linker.marked t ns p key.val &&
        (a.info.context.methods.lookup key.val).isNone && (a.info.context.qualified.lookup key.val).isNone
    if known then some (identifier v ns ps ls ctx p hint)
    else hook ns ps go ls ctx keys ⟨span, .ident p⟩ hint group
  | e => hook ns ps go ls ctx keys e hint group

def Site.view (a : Site d path l) (k : Key) (fuel : Nat) := Private.view d a.world a.scope k fuel

/-- The class adapter recovers hidden methods and type-only imports
with their original constraints. The subject remains out of scope. -/
def Site.classView (a : Site d path l) (k : Key) :=
  a.info.context.checkView (Private.hide a.world k) a.scope.visible fun x =>
    if x = k ∨ x = Classes.Adapter.alternative k then none else a.scope.visible.unavailable x

def Inserted (a : Site d path l) (k : Key) (req : Classes.Adapter.Spec) (rhs : Surface.Expr)
    (u : Core.Term (a.world.frag.sum Classes.Adapter.privateNames) req.2.ctx req.2.plain.body) : Prop :=
  ∃ (B : Classes.Backend a.world.frag) (b : Classes.Body _ req.2.plain),
    B.data = a.world.data ∧ Classes.Adapter.Installed a.world a.info.context.factories B.instances ∧
    Classes.Adapter.TypedAt (a.classView k) (a.info.context.inactiveScope a.scope.visible) req.1 rhs.val _ b ∧
    Classes.Adapter.Inserts (B.map Core.Hom.left) req.2 b u

/-- Keep the term from the private check for substitution at a client
use. A model for the private signature must be supplied separately. -/
structure Candidate (a : Site d path l) (k : Key) (req : Classes.Adapter.Spec) (rhs : Surface.Expr) (fuel : Nat) where
  installed : ∃ rs, Classes.Adapter.Installed a.world a.info.context.factories rs
  term : Core.Term (a.view k fuel).frag req.2.ctx req.2.plain.body
  lowered : (∃ c, Classes.Adapter.ChildOf a.scope.visible req.1 (Classes.Adapter.slots req.2) rhs.val term c ∧
    c.Lowered (w := a.view k fuel)) ∨ Inserted a k req rhs term

def candidate (a : Site d path l) (k : Key) (req : Classes.Adapter.Spec) (rhs : Surface.Expr) (fuel : Nat)
    (formals : List Surface.Name := []) :
    Check (Candidate a k req rhs fuel) := do
  let ctx := a.info.context
  let some ⟨rs, hr⟩ := Classes.Adapter.load a.world ctx.factories | reject l "invalid earlier instance table"
  let v := a.view k fuel
  let hook := Private.givenForeign d a.world a.scope k fuel rhs
    (priorReferences a v (d.hooks.runGroup v a.rules a.types))
  let go := fun ps => Linker.representationKeys formals (synthGroup v hook a.scope.visible ps fuel)
  let q := req.2
  match Classes.Adapter.checkChild go ctx req.1 (Classes.Adapter.slots q) rhs q.ctx q.plain.body none with
  | .ok ⟨(u, c), ok⟩ => return ⟨⟨rs, hr⟩, u, .inl ⟨c, ok⟩⟩
  | .error e =>
    if formals.any (fun x => (a.scope.visible.constructorAt [x.val]).isSome) then throw e
    let B : Classes.Backend a.world.frag := ⟨a.world.data, rs, fuel⟩
    let ext := B.map (Core.Hom.left (G := Classes.Adapter.privateNames))
    let .ok ⟨b, hb⟩ := Classes.Adapter.checkAt (a.classView k) (ctx.inactiveScope a.scope.visible)
      req.1 rhs fuel q.plain.body | throw e
    let ⟨hc⟩ ← Classes.Adapter.requireClear rhs.span (Classes.Adapter.clearUses b)
    match h : ext.body q b with
    | none => reject rhs.span "unsatisfied prerequisite of inactive inline"
    | some u => return ⟨⟨rs, hr⟩, u, .inr ⟨B, b, rfl, hr, hb, hc, ext.translate_sound h⟩⟩

/-- The original binding is curried in source order. Check the plain
type with exactly its declared dictionaries. No equation between
alternatives or interpretation of a foreign printer is implied. -/
structure Body (d : Spine t ss) (path : Key) (l : Surface.Span) (ts : Surface.Targets)
    (b : Surface.Binding Surface.Expr) where
  off : selected t ts = false
  site : Site d path l
  name : Surface.Name
  rhs : Surface.Expr
  source : bindingRhs b = some (name, rhs)
  primary : String
  dest : ∃ fresh, Linker.Destination site.scope name (site.scope.key primary) fresh
  formals : Linker.formalsOK site.scope.visible (Linker.paramsOf b)
  req : Classes.Adapter.Spec
  prior : Expected site primary req
  finalType : declared d.development (site.scope.key primary) = some (.value req.2.lower)
  clear : TupleShape.clear req.2.plain.body
  arity : (Linker.paramsOf b).length ≤ Directives.arity req.2.plain.body
  fuel : Nat
  body : Candidate site (site.scope.key primary) req rhs fuel

def checkInline (d : Spine t ss) (path : Key) (l : Surface.Span) (ts : Surface.Targets)
    (b : Surface.Binding Surface.Expr) (fuel := 512) : Check (Body d path l ts b) := do
  let a ← locate d path l fuel
  if off : selected t ts = false then
    match src : bindingRhs b with
    | none => reject l "unsupported inactive inline binding"
    | some (name, rhs) =>
      let ⟨⟨(k, fresh), dest⟩⟩ ← (Linker.destination a.scope name).map ULift.up
      let x := k.getLast?.getD ""
      if localKey : k = a.scope.key x then
        let ⟨⟨req, prior⟩⟩ ← (expected a x).map ULift.up
        if ok : Linker.formalsOK a.scope.visible (Linker.paramsOf b) ∧
            (Linker.paramsOf b).length ≤ Directives.arity req.2.plain.body then
          if sig : declared d.development (a.scope.key x) = some (.value req.2.lower) ∧
              TupleShape.clear req.2.plain.body then
            let ⟨typed⟩ ← (candidate a (a.scope.key x) req rhs fuel).map ULift.up
            return ⟨off, a, name, rhs, src, x, ⟨fresh, localKey ▸ dest⟩, ok.1, req, prior,
              sig.1, sig.2, ok.2, fuel, typed⟩
          else reject l "inactive inline scheme mismatch or ambiguous tuple grouping"
        else reject l "invalid inactive inline formals"
      else reject l "nonlocal inactive inline subject"
  else reject l "inline already selected"

def Covered (d : Spine t ss) (p : Key × Surface.Decl) : Prop :=
  ∀ ts b, p.2.val = .value (.inline ts b) → selected t ts = false → Nonempty (Body d p.1 p.2.span ts b)

def checkOne (d : Spine t ss) (p : Key × Surface.Decl) : Check (PLift (Covered d p)) :=
  match h : p.2.val with
  | .value (.inline ts b) =>
    if off : selected t ts = false then
      (checkInline d p.1 p.2.span ts b).map fun a => ⟨fun _ _ eq _ => by cases h.symm.trans eq; exact ⟨a⟩⟩
    else .ok ⟨fun _ _ eq excluded => by cases h.symm.trans eq; contradiction⟩
  | .value (.plain ..) | .value (.recursive ..) | .value (.transform ..) | .directive .. | .spec ..
  | .types .. | .modules .. | .moduleAlias .. | .moduleDef .. | .backendModules .. | .claim ..
  | .classDef .. | .instanceDef .. | .relations .. => .ok ⟨fun _ _ eq _ => by cases h.symm.trans eq⟩

/-- For a single selection, check every excluded inline, even one
that would have been selected in the other prover. -/
def checkInlines (d : Spine t ss) : Check (PLift (∀ p ∈ declarations d.source.inputs, Covered d p)) :=
  checkAll (checkOne d) (declarations d.source.inputs)

variable (h : Spine .hol ss) (i : Spine .isabelle ss)

abbrev Pair (k : Key) (l : Surface.Span) (ts : Surface.Targets) (b : Surface.Binding Surface.Expr) :=
  {p : Body h k l ts b × Body i k l ts b //
    p.1.primary = p.2.primary ∧ p.1.req.2 = p.2.req.2 ∧
    sameScope p.1.site.scope.visible p.2.site.scope.visible ∧
    p.1.site.info.context.factories = p.2.site.info.context.factories}

attribute [local instance] Private.profileEq

def checkPair (k : Key) (l : Surface.Span) (ts : Surface.Targets) (b : Surface.Binding Surface.Expr) :
    Check (Pair h i k l ts b) := do
  let a ← checkInline h k l ts b
  let c ← checkInline i k l ts b
  if ok : a.primary = c.primary ∧ a.req.2 = c.req.2 ∧ sameScope a.site.scope.visible c.site.scope.visible ∧
      a.site.info.context.factories = c.site.info.context.factories then
    return ⟨(a, c), ok⟩
  else reject l "different inactive inline subjects, schemes, scopes or instances"

end Silmaril.Logic.Lem.Directives.Inactive
