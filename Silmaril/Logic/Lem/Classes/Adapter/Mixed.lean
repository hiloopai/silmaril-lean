module

public import Silmaril.Logic.Lem.Classes.Adapter.Declaration

/-! # Qualified declarations with premises checked by the enclosing policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Scope DeclPremise Extension Check reject)

/-- Core introduces the last dictionary at local index zero. -/
def slots (q : Qualified) : List String := q.needs.reverse.map dictionaryName

/-- Identification of a child by its exact namespace, type parameters,
source node, dictionary locals, context, result type and term. -/
inductive ChildOf {F : Fragment} (ns : Namespace) (ps ls : List String) (e : Surface.ExprNode) :
    {n d : Nat} → {Γ : Ctx n d} → {a : Ty n} → Term F Γ a → DeclPremise F → Prop where
  | mk {Γ a} (t : Term F Γ a) : ChildOf ns ps ls e t ⟨ns, ps, ls, Γ, e, a, t⟩

abbrev CheckChildren (w : World) (ns : Namespace) := (ps : List String) → Elaboration.RecurKeys w ns ps

/-- An installer either passes the expected type key unchanged, or
already has independent evidence of the same key at the bare name. -/
def Delegated {n} {a : Ty n} (ctx : Context) (ns : Namespace) (ls : List String) (e : Surface.ExprNode)
    (key : Option (TupleShape.Key a)) (group : Option (Ty n)) : Prop :=
  group = key.map Subtype.val ∨ group = none ∧ ∃ p k,
    Spine e p [] ∧ p.root.val ∉ ls ∧ key = some k ∧ Inferred (s := ⟨n, a⟩) ctx ns [] e k

/-- A bare qualified alias has a dictionary prefix in the runtime world.
Check its plain interface here and delegate the original term. -/
def childKey {n} {a : Ty n} (ctx : Context) (ns : Namespace) (ls : List String) (e : Surface.Expr)
    (key : Option (TupleShape.Key a)) : Check {g // Delegated ctx ns ls e.val key g} :=
  match key with
  | none => .ok ⟨none, .inl rfl⟩
  | some k => do
    if let some ⟨(p, []), hp⟩ := spine e.val then
      if free : p.root.val ∉ ls then
        if let some ⟨actual, ha⟩ := inferKey ctx ns [] e.val ⟨n, a⟩ then
          if eq : actual = k then return ⟨none, .inr ⟨rfl, p, k, hp, free, rfl, eq ▸ ha⟩⟩
          else reject e.span "conflicting qualified tuple grouping"
    return ⟨some k.val, .inl rfl⟩

def checkChild {w : World} {ns : Namespace} (go : CheckChildren w ns) (ctx : Context) (ps ls : List String)
    (e : Surface.Expr) {n d : Nat} (Γ : Ctx n d) (a : Ty n) (key : Option (TupleShape.Key a)) :
    Check {v : Term w.frag Γ a × DeclPremise w.frag //
      ChildOf ns ps ls e.val v.1 v.2 ∧ v.2.Lowered (w := w)} :=
  if h : n = ps.length ∧ d = ls.length then
    match n, d, h.1, h.2, Γ, a, key with
    | _, _, rfl, rfl, Γ, a, key => do
      let group ← childKey ctx ns ls e key
      let ⟨ty, child⟩ ← go ps ls Γ (.empty Γ) e (some a) group.val
      if eq : ty = a then
        let c := eq ▸ child
        return ⟨(c.term, c.declPremise), .mk _, c.lowers⟩
      else reject e.span "incorrect type of qualified body"
  else reject e.span "inconsistent dictionary telescope"

/-- A mixed implicit scheme is a proposal. Only checking the original
expression at that scheme permits installation. -/
inductive Destination (w : World) (s : Scope) (info : Inventory) (node : Surface.DeclNode) :
    Surface.Expr → Spec → Elaboration.Key → Elaboration.Publication → Note → Prop where
  | value (x rhs ps q) :
      binding node = some (x, rhs) → replacement s node = none →
      (info.spec s (primary s x) = some (ps, q) ∨
        info.spec s (primary s x) = none ∧ ps = Elaboration.inferredNames q.plain.arity) →
      Destination w s info node rhs (ps, q) (s.key (primary s x))
        (definitionNames (primary s x)) (info.valueNote s (primary s x) rhs q)
  | replacement (k rhs req) (sym : w.frag.Const req.2.lower) :
      replacement s node = some (k, rhs) → info.original s k = some req → w.lookup k = some ⟨_, sym⟩ →
      Destination w s info node rhs req (alternative k) (replacementNames k) (.replacement k)

abbrev Fields (w : World) (r : Profile) :=
  ∀ i, Term w.frag r.spec.ctx (r.cls.field r.spec.plain.body i)

/-- All source bodies are required premises in the preceding world.
The policy fixes their dictionary scopes and the resulting definitions. -/
inductive Mixed (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory) :
    Elaboration.Publication → World → Note → List (DeclPremise w.frag) → Prop where
  | value {e ps q k p note c} (u : Term w.frag q.ctx q.plain.body) :
      Destination w s info d.val e (ps, q) k p note → q.Valid → w.lookup k = none →
      ChildOf s.visible ps (slots q) e.val u c →
      Mixed w s d info p (w.extend k q.lower (abstractArgs (q.domains Ty.param) u)) note [c]
  | factory (a : Source.ParsedInstance) (xs : Fields w a.profile)
      (cs : a.profile.cls.Field → DeclPremise w.frag) {old} :
      info.Instance s.visible d.val a → a.profile.cls ∉ info.context.erased →
      freshInstance s info.context a.profile → w.lookup (s.key (factoryName d.span)) = none →
      Reports w info.context a.profile old →
      (∀ i, ChildOf s.visible a.params (slots a.profile.spec) (a.bodies i).val (xs i) (cs i)) →
      Mixed w s d info (instanceNames d.span)
        (w.extend (s.key (factoryName d.span)) a.profile.builder.lower
          (abstractArgs (a.profile.spec.domains Ty.param) (Dictionary.pack w.data xs)))
        (.factory (s.key (factoryName d.span)) a.profile old) (List.ofFn cs)
  | inactive (a : Source.ParsedInstance) (xs : Fields w a.profile)
      (cs : a.profile.cls.Field → DeclPremise w.frag) {old} :
      info.Instance s.visible d.val a → a.profile.cls ∈ info.context.erased →
      freshInstance s info.context a.profile → w.lookup (s.key (factoryName d.span)) = none →
      Reports w info.context (emptyProfile a.profile) old →
      (∀ i, ChildOf s.visible a.params (slots a.profile.spec) (a.bodies i).val (xs i) (cs i)) →
      Mixed w s d info (instanceNames d.span)
        (w.extend (s.key (factoryName d.span)) _ (emptyBody a.profile))
        (.factory (s.key (factoryName d.span)) (emptyProfile a.profile) old) (List.ofFn cs)

structure CheckedChange (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory) where
  world : World
  extension : Extension w world
  publication : Elaboration.Publication
  note : Note
  children : List (DeclPremise w.frag)
  rule : Mixed w s d info publication world note children
  checked : ∀ c ∈ children, c.Lowered (w := w)

variable {w : World} {s : Scope} {d : Surface.Decl} {info : Inventory}

def mixedValue (go : CheckChildren w s.visible) (name : Option Elaboration.Key) {e ps q k p note}
    (h : Destination w s info d.val e (ps, q) k p note) : Check (CheckedChange w s d info) :=
  if hv : q.Valid ∧ (w.lookup k).isNone then
    (expectedKey s.visible name q.plain e.span).bind fun key =>
    (checkChild go info.context ps (slots q) e q.ctx q.plain.body key).bind fun ⟨(t, c), ht, hc⟩ => do
    have hf := Option.isNone_iff_eq_none.mp hv.2
    return ⟨_, .add w k _ _ hf, _, _, _, .value t h hv.1 hf ht, by simpa using hc⟩
  else reject d.span "invalid qualified scheme or duplicate definition"

def mixedFactory (go : CheckChildren w s.visible) (fuel : Nat) : Check (CheckedChange w s d info) :=
  (info.readInstance s.visible fuel d).bind fun ⟨a, ha⟩ =>
  let r := a.profile
  let k := s.key (factoryName d.span)
  if h : freshInstance s info.context r ∧ (w.lookup k).isNone then
    have hf := Option.isNone_iff_eq_none.mp h.2
    let check := fun i => checkChild go info.context a.params (slots r.spec) (a.bodies i) r.spec.ctx
      (r.cls.field r.spec.plain.body i) (fieldKey s.visible r i)
    (Elaboration.gather check).bind fun fields =>
    let xs := fun i => (fields i).val.1
    let cs := fun i => (fields i).val.2
    have ok : ∀ c ∈ List.ofFn cs, c.Lowered (w := w) := by
      intro c hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact (fields i).property.2
    if he : r.cls ∈ info.context.erased then
      (overlap w info.context (emptyProfile r) d.span fuel).bind fun ⟨_, ho⟩ =>
      .ok ⟨_, .add w k _ _ hf, _, _, _, .inactive a xs cs ha he h.1 hf ho (fun i => (fields i).property.1), ok⟩
    else
      (overlap w info.context r d.span fuel).bind fun ⟨_, ho⟩ =>
      .ok ⟨_, .add w k _ _ hf, _, _, _, .factory a xs cs ha he h.1 hf ho (fun i => (fields i).property.1), ok⟩
  else reject d.span "duplicate instance identity"

/-- Recover arguments in order from the flattened inferred arrow. -/
def tupleDomain {n} : Nat → Ty n → Option (Ty n × Ty n)
  | 1, .arr a b => some (a, b)
  | k+2, .arr a b => do
    let (c, r) ← tupleDomain (k+1) b
    return (.prod a c, r)
  | _, _ => none

def regroup {n} : List Nat → Ty n → Option (Ty n)
  | [], a => some a
  | k :: ks, a => do
    let (x, b) ← tupleDomain k a
    return .arr x (← regroup ks b)

def propose (w : World) (ctx : Context) (ns : Namespace) (fuel : Nat) (rhs : Surface.Expr) :
    Option Qualified := do
  let (ps, body) := match rhs.val with
    | .lambda args b => (args, b)
    | _ => ([], rhs)
  let groups ← ps.mapM formalGroup
  let expr ← Elaboration.resolveExpr (hintWorld w ctx) ns fuel []
    (Elaboration.curry groups.flatten body)
  let rs ← load w ctx.factories
  let ⟨sig, t⟩ ← Inference.generalize expr.val
  let needs ← (Backend.mk w.data rs.val fuel).requirements t
  let ty ← regroup (groups.map List.length) sig.body
  return ⟨⟨sig.arity, ty⟩, needs.eraseDups⟩

def mixed (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory)
    (go : CheckChildren w s.visible) (fuel : Nat) : Check (CheckedChange w s d info) :=
  if d.val matches .instanceDef .. then mixedFactory go fuel
  else match hr : replacement s d.val with
    | some (k, e) =>
      match hs : info.original s k with
      | none => reject d.span "missing original overload"
      | some (ps, q) =>
        match Link.qualified? w k q with
        | none => reject d.span "missing original symbol"
        | some sym => mixedValue go (some k) (.replacement k e (ps, q) sym.val hr hs sym.property)
    | none =>
      match hb : binding d.val with
      | none => reject d.span "expected a qualified binding"
      | some (x, rhs) =>
        match hs : info.spec s (primary s x) with
        | some (ps, q) => mixedValue go (some (s.key (primary s x))) (.value x rhs ps q hb hr (.inl hs))
        | none =>
          match propose w info.context s.visible fuel rhs with
          | none => reject d.span "cannot infer mixed constrained binding"
          | some q => mixedValue go none (.value x rhs _ q hb hr (.inr ⟨hs, rfl⟩))

end Silmaril.Logic.Lem.Classes.Adapter
