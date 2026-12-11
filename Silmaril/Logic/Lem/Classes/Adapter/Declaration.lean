module

public import Silmaril.Logic.Lem.Classes.Adapter.Inactive
public import Silmaril.Logic.Lem.Classes.Adapter.Interfaces
public import Silmaril.Logic.Lem.Classes.Adapter.Publication

/-! # Typing and installation of class-specific declaration bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Key Namespace Scope Extension Check reject)

inductive Note where
  | cls (c : Class) (fields : List c.Field)
  | factory (k : Key) (r : Profile) (overridden : Option Profile)
  | specification (k : Key) (q : Spec)
  | definition (k : Key) (q : Qualified)
  | typeOnly (k : Key) (q : Qualified)
  | inferred (k : Key) (x : Elaboration.Shape.Binding)
  | replacement (k : Key)

/-- Freeze identities at their declarations. Subsequent definitions
and uses recover the original types and class identities. -/
structure Inventory where
  classes : List Class := []
  specs : List (Key × Spec) := []
  context : Context := {}

def Inventory.add (info : Inventory) : Note → Inventory
  | .cls c is =>
    let dst := targetClass c is
    let keys := (List.finRange dst.methods.length).map fun i =>
      (methodKey dst i, (⟨dst, i⟩ : Σ d : Class, d.Field))
    let hidden := (otherFields c is).map fun i => (inactiveKey c i, (⟨c, i⟩ : Σ d : Class, d.Field))
    { info with classes := c :: info.classes
                context.methods := keys ++ info.context.methods
                context.inactive := hidden ++ info.context.inactive
                context.selections := if properSelection c is then ⟨c, is⟩ :: info.context.selections
                  else info.context.selections
                context.erased := if is.isEmpty then c :: info.context.erased else info.context.erased }
  | .factory k r _ => { info with context.factories := (k, r) :: info.context.factories }
  | .specification k q => { info with specs := (k, q) :: info.specs }
  | .definition k q => { info with context.qualified := (k, q) :: info.context.qualified }
  | .typeOnly k q => { info with context.typeOnly := (k, q) :: info.context.typeOnly }
  | .inferred k x => { info with context.inferred := (k, x) :: info.context.inferred }
  | .replacement k => { info with context.replacements := (k, alternative k) :: info.context.replacements }

/-- Restrict to factories with reachable source declarations for a lexical
report. Instance resolution uses the whole preceding inventory. -/
def Inventory.visible (info : Inventory) (ns : Namespace) : Inventory :=
  { info with context.factories := info.context.factories.filter (fun f => hasMetadata f.1 ns) }

def Inventory.constraints (info : Inventory) (ns : Namespace) : Source.Lookup :=
  fun p => (lookupClass ns info.classes p).map info.context.carrierClass

abbrev Inventory.Instance (info : Inventory) (ns : Namespace) :=
  Source.InstanceUsing ns (lookupClass ns info.classes) (info.constraints ns)

abbrev Inventory.readInstance (info : Inventory) (ns : Namespace) :=
  Source.readInstanceUsing ns (lookupClass ns info.classes) (info.constraints ns)

/-- An unqualified specification supplied by the ordinary lexical pass
has an empty dictionary prefix. -/
def Inventory.spec (info : Inventory) (s : Scope) (x : String) : Option Spec :=
  info.specs.lookup (s.key x) <|> (s.pending.lookup x).map fun sig => (sig.params, ⟨sig.scheme, []⟩)

def interfaceSource : Surface.ExprNode → List Surface.Pattern × Surface.ExprNode
  | .lambda ps e => (ps, e.val)
  | e => ([], e)

/-- An optional second note must justify the inferred grouping from
the same unsigned job in the original lexical environment. -/
inductive InferredNote (info : Inventory) (s : Scope) (d : Surface.Decl) : Note → Note → Prop where
  | mk {q : Qualified} {k x rhs} (a : Elaboration.Shape.Scheme q.plain) :
      binding d.val = some (x, rhs) → s.key (primary s x) = k → info.spec s (primary s x) = none →
      Inferred info.context s.visible (interfaceSource rhs.val).1 (interfaceSource rhs.val).2 a →
      InferredNote info s d (.definition k q) (.inferred k ⟨q.plain, a⟩)

def inferredNote (info : Inventory) (s : Scope) (d : Surface.Decl) :
    (n : Note) → Option {m // InferredNote info s d n m}
  | .definition k q =>
    if TupleShape.clear q.plain.body then none else
    match h : binding d.val with
    | none => none
    | some (x, rhs) =>
      if ok : s.key (primary s x) = k ∧ (info.spec s (primary s x)).isNone then do
        let u := interfaceSource rhs.val
        let ⟨a, ha⟩ ← inferKey info.context s.visible u.1 u.2 q.plain
        return ⟨_, .mk a h ok.1 (Option.isNone_iff_eq_none.mp ok.2) ha⟩
      else none
  | _ => none

/-- The alternate body must have exactly the original qualified scheme.
Retain declared names for annotations and use hidden names for inference. -/
def Inventory.original (info : Inventory) (s : Scope) (k : Key) : Option Spec := do
  if let some ⟨c, i⟩ := info.context.methods.lookup k then
    let .classDef _ _ (.ty x) _ ← s.exports.symbols.sources.lookup c.path | none
    return ([x.val], c.signature i)
  let q ← info.context.qualified.lookup k
  let ps := ((info.specs.lookup k).map Prod.fst).getD (Elaboration.inferredNames q.plain.arity)
  return (ps, q)

/-- Name of the instance module generated by the pinned typechecker.
Its uniqueness is local to one module and independent of prerequisites. -/
def instanceModule (p : Profile) : String :=
  let head := match p.spec.plain.body with
    | .param _ => "var"
    | .nat => "nat"
    | .bool => "bool"
    | .list _ => "list"
    | .arr .. => "fun"
    | .prod .. => "tup" ++ toString p.spec.plain.arity
    | .named c .. => String.intercalate "_" (c.modulePath ++ [c.name])
  String.intercalate "_" (["Instance"] ++ p.cls.path ++ [head])

def freshInstance (s : Scope) (ctx : Context) (p : Profile) : Bool :=
  !s.modules.contains (instanceModule p) && ctx.factories.all (fun (k, r) =>
    k.dropLast != s.path || instanceModule r != instanceModule p)

/-- Warn only about the previously selected ordinary instance. Selection
uses the preceding table at the new (possibly open) head. -/
def prior {F : Fragment} {n : Nat} {g : Goal n} (e : Evidence F g) : Option Profile :=
  (e.root.filter fun old => !old.profile.isDefault).map Entry.profile

def Reports (w : World) (ctx : Context) (p : Profile) (old : Option Profile) : Prop :=
  let g := Goal.mk p.cls p.spec.plain.body
  ∃ rs, Installed w ctx.factories rs ∧
    ((¬ Derivable (overlapTable rs p) g ∧ old = none) ∨
      ∃ e : Evidence w.frag g, Selected (overlapTable rs p) e ∧ old = prior e)

def overlap (w : World) (ctx : Context) (p : Profile) (span : Surface.Span) (fuel : Nat) :
    Check {old // Reports w ctx p old} := do
  let some ⟨rs, hr⟩ := load w ctx.factories | reject span "invalid class instance table"
  match h : resolve (overlapTable rs p) fuel ⟨p.cls, p.spec.plain.body⟩ with
  | .exhausted => reject span "instance overlap search exhausted"
  | .missing => return ⟨none, rs, hr, .inl ⟨resolve_missing h, rfl⟩⟩
  | .found e => return ⟨prior e, rs, hr, .inr ⟨e, resolve_selected h, rfl⟩⟩

/-- Newest warning first, with the canonical key of the new factory. -/
def overrides (notes : List Note) : List (Key × Profile) :=
  notes.filterMap fun n => match n with
    | .factory k _ (some old) => some (k, old)
    | _ => none

/-- Every case identifies the original syntax, the exact symbols added
to the preceding world and the frozen metadata for subsequent uses. -/
inductive Installs (target : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl)
    (info : Inventory) : Elaboration.Publication → World → Note → Prop where
  | cls (c : Class) {flag x arg ms v}
      {keys : List {slot // MethodKey s.visible arg (activeMethods target ms) slot}} :
      d.val = .classDef flag x arg ms → clearMethods s (activeMethods target ms) →
      Source.ClassIn s.visible s.path d.val c →
      (let dst := targetClass c (activeFields target d.val c)
       Projections dst w (List.finRange dst.methods.length) v) →
      Installs target w s d info (classNames s x.val (activeMethods target ms) (keys.map Subtype.val))
        v (.cls c (activeFields target d.val c))
  | instanceDef (a : Source.ParsedInstance) (body : Body w.frag a.profile.builder.lower) {old} :
      info.Instance s.visible d.val a →
      a.profile.cls ∉ info.context.erased → info.context.selection? a.profile.cls = none →
      freshInstance s info.context a.profile → w.lookup (s.key (factoryName d.span)) = none →
      Reports w info.context a.profile old → Constructs w info.context s.visible a body →
      Installs target w s d info (instanceNames d.span) (w.extend (s.key (factoryName d.span)) _ body)
        (.factory (s.key (factoryName d.span)) a.profile old)
  | inactive (a : Source.ParsedInstance) {old} :
      info.Instance s.visible d.val a → a.profile.cls ∈ info.context.erased →
      freshInstance s info.context a.profile → w.lookup (s.key (factoryName d.span)) = none →
      Reports w info.context (emptyProfile a.profile) old →
      InactiveFields w info.context s.visible s.visible.unavailable a →
      Installs target w s d info (instanceNames d.span)
        (w.extend (s.key (factoryName d.span)) _ (emptyBody a.profile))
        (.factory (s.key (factoryName d.span)) (emptyProfile a.profile) old)
  | specification (x ascii ty) (sig : Source.SignatureIn s.visible (info.constraints s.visible) ty) :
      d.val = .spec x ascii ty →
      Installs target w s d info (signatureNames x.val ascii sig) w (.specification (s.key x.val) (sig.sig.params, sig.qualified))
  | replacement (k e) (req : Spec) (out : Backend.Declaration w.frag) (sym : w.frag.Const req.2.lower) :
      replacement s d.val = some (k, e) → info.original s k = some req →
      w.lookup k = some ⟨_, sym⟩ → w.lookup (alternative k) = none →
      Defines w info.context s.visible e (some req) out →
      Installs target w s d info (replacementNames k) (w.extend (alternative k) _ out.2) (.replacement k)
  | value (x e) (out : Backend.Declaration w.frag) :
      binding d.val = some (x, e) → w.lookup (s.key (primary s x)) = none →
      Defines w info.context s.visible e (info.spec s (primary s x)) out →
      Installs target w s d info (definitionNames (primary s x))
        (w.extend (s.key (primary s x)) _ out.2) (.definition (s.key (primary s x)) out.1)

structure Change (target : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory) where
  world : World
  extension : Extension w world
  publication : Elaboration.Publication
  note : Note
  installs : Installs target w s d info publication world note

def change (target : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl)
    (info : Inventory) (fuel : Nat) : Check (Change target w s d info) := do
  let lookup := info.constraints s.visible
  match hd : d.val with
  | .classDef _ _ arg ms =>
    if h : clearMethods s (activeMethods target ms) then
      (Source.readClassIn s.visible fuel s.path d).bind fun ⟨c, hc⟩ => do
        let dst := targetClass c (activeFields target d.val c)
        let ⟨v, f, hf⟩ ← project d.span dst w (List.finRange dst.methods.length)
        let keys := methodKeys s.visible arg (activeMethods target ms) fuel
        return ⟨v, f, _, _, .cls c (keys := keys) hd h hc hf⟩
    else reject d.span "duplicate or invalid method name"
  | .instanceDef .. =>
    (info.readInstance s.visible fuel d).bind fun ⟨v, hv⟩ =>
    let k := s.key (factoryName d.span)
    if h : freshInstance s info.context v.profile ∧ (w.lookup k).isNone then
      have hf := Option.isNone_iff_eq_none.mp h.2
      if ha : v.profile.cls ∈ info.context.erased then
        (checkInactive w info.context s.visible s.visible.unavailable v d.span fuel).bind fun ok =>
        (overlap w info.context (emptyProfile v.profile) d.span fuel).bind fun ⟨_, ho⟩ =>
        .ok ⟨_, .add w k _ (emptyBody v.profile) hf, _, _, .inactive v hv ha h.1 hf ho ok.down⟩
      else if hs : (info.context.selection? v.profile.cls).isNone then
        (factory w info.context s.visible v d.span fuel).bind fun ⟨t, ht⟩ =>
        (overlap w info.context v.profile d.span fuel).bind fun ⟨_, ho⟩ =>
        .ok ⟨_, .add w k _ t hf, _, _, .instanceDef v t hv ha
          (Option.isNone_iff_eq_none.mp hs) h.1 hf ho ht⟩
      else reject d.span "selected instance needs the composed field checker"
    else reject d.span "duplicate instance identity"
  | .spec x ascii ty =>
    (Source.signatureIn s.visible lookup fuel ty).bind fun a =>
      .ok ⟨w, .id w, _, _, .specification x ascii ty a hd⟩
  | _ =>
    match hr : replacement s d.val with
    | some (k, e) =>
      match hs : info.original s k with
      | none => reject d.span "missing original overloaded signature"
      | some req =>
        match Link.qualified? w k req.2 with
        | none => reject d.span "missing original overloaded symbol"
        | some sym =>
          if fresh : (w.lookup (alternative k)).isNone then
            have hf := Option.isNone_iff_eq_none.mp fresh
            (definition w info.context s.visible e (some req) fuel (some k)).bind fun ⟨out, ho⟩ =>
              .ok ⟨_, .add w (alternative k) _ out.2 hf, _, _, .replacement k e req out sym.val hr hs sym.property hf ho⟩
          else reject d.span "duplicate inline replacement"
    | none =>
      match h : binding d.val with
      | none => reject d.span "expected a qualified definition"
      | some (x, e) => do
        let k := s.key (primary s x)
        if fresh : (w.lookup k).isNone then
          have hf := Option.isNone_iff_eq_none.mp fresh
          (definition w info.context s.visible e (info.spec s (primary s x)) fuel (some k)).bind fun ⟨out, ho⟩ =>
            .ok ⟨_, .add w k _ out.2 hf, _, _, .value x e out h hf ho⟩
        else reject d.span "duplicate qualified definition"

end Silmaril.Logic.Lem.Classes.Adapter
