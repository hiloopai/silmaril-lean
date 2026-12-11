module

public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Planning certified Lem directive jobs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Elaboration

def address (ns : Namespace) (kind : Surface.Component) (p : Surface.Path) :
    Check {k // Address ns kind p k} :=
  let err : Surface.Diagnostic := ⟨p.root.span, s!"unbound {repr kind} {repr (components p)}"⟩
  match kind with
  | .function => do
    let some m := ns.moduleAt (components p).dropLast | .error err
    match hx : (components p).getLast? with
    | none => .error err
    | some x =>
      match hk : m.val.values.lookup x with
      | none => .error err
      | some k => return ⟨k, .value m.property hx hk⟩
  | .mod => do
    let some m := ns.moduleAt (components p) | .error err
    return ⟨m.val.identity, .mod m.property⟩
  | .ty =>
    match h : ns.typeAt (components p) with
    | some c => .ok ⟨c.modulePath ++ [c.name], .ty h⟩
    | none =>
      if b : components p ∈ [["bool"], ["nat"], ["list"]] then .ok ⟨_, .builtin b⟩ else .error err
  | .field => reject p.root.span "no field namespace in the directive adapter"

abbrev Proposal (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) :=
  {cmd // Plans t s d cmd}

variable {t : Surface.Target} {s : Scope}

def destination (s : Scope) (x : Surface.Name) :
    Check {v : Key × Option String // Destination s x v.1 v.2} :=
  if isAlias : x.val ∈ s.aliases then
    match found : s.visible.values.lookup x.val with
    | none => reject x.span "unbound inline ASCII alias"
    | some k =>
      let y := k.getLast?.getD ""
      if pending : k = s.key y ∧ (s.pending.lookup y).isSome then
        .ok ⟨(s.key y, some y), .pending isAlias (found.trans (congrArg some pending.1)) pending.2⟩
      else .ok ⟨(k, none), .alias isAlias found⟩
  else .ok ⟨(_, _), .local isAlias⟩

def binding {d b} (l : Surface.Span) (h : BindingAt t d b) : Check (Proposal t s d) :=
  match e : bindingRhs b with
  | none => reject l "unsupported inline binding head"
  | some (x, rhs) => do
    let ⟨(k, fresh), dest⟩ ← destination s x
    if ok : formalsOK s.visible (paramsOf b) then
      if free : locked t s.visible ⟨x, []⟩ k = false then
        return ⟨.template k fresh (paramsOf b).length rhs, .template (.binding h e dest ok free)⟩
      else reject l "duplicate inline representation"
    else reject l "inline formals must be distinct variables"

/-- In Function.lem the specification names ($) and the plain definition
uses its ASCII alias apply. Discharge only that pending local key. A plain
definition does not itself mark the value for inline expansion. -/
def aliasDefinition (t : Surface.Target) (s : Scope) (ts : Surface.Targets)
    (b : Surface.Binding Surface.Expr) : Option (Check (Proposal t s (.value (.plain ts b)))) :=
  match body : bindingRhs b with
  | none => none
  | some (x, rhs) => do
    if ok : selected t ts ∧ x.val ∈ s.aliases ∧ formalsOK s.visible (paramsOf b) then
      let k ← s.visible.values.lookup x.val
      let y := k.getLast?.getD ""
      if h : s.visible.values.lookup x.val = some (s.key y) ∧ (s.pending.lookup y).isSome then
        return .ok ⟨.template (s.key y) (some y) (paramsOf b).length rhs,
          .template (.aliasDefinition ok.1 body ok.2.1 h.1 h.2 ok.2.2)⟩
      else none
    else none

def admin {d sym op} (l : Surface.Span) (h : Metadata s d sym op) :
    Check (Proposal t s (.directive d)) :=
  if active : Elaboration.active t (.directive d) then .ok ⟨.admin sym op, .admin active h⟩
  else reject l "directive not selected"

def plainPromise? (s : Scope) (x : String) : Option {sig // PlainPromise s x sig} :=
  match pending : s.pending.lookup x with
  | none => none
  | some sig =>
    (s.block.take (s.block.length - s.remaining.length)).attach.findSome? fun
      | ⟨⟨l, .spec n ascii ty⟩, mem⟩ =>
        if ok : n.val = x ∧ parameters ty.quant = some sig.params then
          some ⟨sig, pending, l, n, ascii, ty, mem, ok⟩
        else none
      | _ => none

/-- Resolve the written spelling first. Only the pending canonical key
in this block can be discharged by a quotation-free source expression. -/
def replacementKey (t : Surface.Target) (s : Scope) (dst : Surface.Target) (p : Surface.Path)
    (xs : List Surface.Name) (rhs : Surface.Expr) :
    Check {a : Key × Option String // TemplateAt t s (.directive (.termRep dst .function p xs (.replacement rhs)))
      a.1 a.2 xs.length (curry (xs.map variablePattern) rhs)} := do
  let ⟨k, hk⟩ ← address s.visible .function p
  let ps := xs.map variablePattern
  if active : t == dst then
    if ok : formalsOK s.visible ps then
      if free : locked t s.visible p k = false then
        let x := k.getLastD ""
        if here : k = s.key x then
          if let some spec := plainPromise? s x then
            if unquoted : Inactive.Replacement.quoted rhs = false then
              return ⟨(s.key x, some x), .fromSpec active (here ▸ hk) ok (here ▸ free) spec.property unquoted⟩
        return ⟨(k, none), .replacement active hk ok free⟩
      else reject p.root.span "duplicate target representation"
    else reject p.root.span "target representation formals must be distinct variables"
  else reject p.root.span "target representation not selected"

def replacement (t : Surface.Target) (s : Scope) (dst : Surface.Target) (p : Surface.Path)
    (xs : List Surface.Name) (rhs : Surface.Expr) :
    Check (Proposal t s (.directive (.termRep dst .function p xs (.replacement rhs)))) := do
  let ⟨(k, fresh), h⟩ ← replacementKey t s dst p xs rhs
  return ⟨.template k fresh xs.length (curry (xs.map variablePattern) rhs), .template h⟩

/-- Shared source checks for intrinsic identities and interpreted type
substitutions. The original formals scope both saturated operands. -/
structure TypeInputs (ns : Namespace) (p : Surface.Path) (xs : List Surface.Param) (rhs : Surface.Ty) where
  k : Key
  subject : Address ns .ty p k
  ps : List String
  params : typeFormals xs = some ps
  unique : ps.Nodup
  a : Core.Ty ps.length
  source : TypeIn ns ps (appliedSource p ps) a
  b : Core.Ty ps.length
  replacement : TypeIn ns ps rhs.val b

def typeInputs (ns : Namespace) (p : Surface.Path) (xs : List Surface.Param) (rhs : Surface.Ty) :
    Check (TypeInputs ns p xs rhs) := do
  let ⟨k, hk⟩ ← address ns .ty p
  match h : typeFormals xs with
  | none => reject rhs.span "unsupported length parameter in representation"
  | some ps =>
    if unique : ps.Nodup then do
      let fuel := 4 * rhs.span.stop.offset + 1
      let ⟨a, ha⟩ ← lowerTypeIn ns ps fuel ⟨p.root.span, appliedSource p ps⟩
      let ⟨b, hb⟩ ← lowerTypeIn ns ps fuel rhs
      return ⟨k, hk, ps, h, unique, a, ha, b, hb⟩
    else reject rhs.span "duplicate type representation parameter"

def typeRepresentation (t : Surface.Target) (s : Scope) (dst : Surface.Target) (p : Surface.Path)
    (xs : List Surface.Param) (rhs : Surface.Ty) :
    Check (Proposal t s (.directive (.typeRep dst p xs rhs))) := do
  if active : t == dst then
    let ⟨k, hk, _, h, unique, a, ha, b, hb⟩ ← typeInputs s.visible p xs rhs
    if eq : b = a then return ⟨.typeRep k, .typeRep (.mk active hk h unique ha (eq ▸ hb))⟩
    else reject rhs.span "distinct types require a checked carrier interpretation"
  else reject rhs.span "type representation not selected"

/-- Unhandled semantic forms can be claimed by another adapter. The common
linker rejects unclaimed active directives and backend imports. -/
def propose (t : Surface.Target) (s : Scope) (l : Surface.Span) :
    (d : Surface.DeclNode) → Option (Check (Proposal t s d))
  | .spec x (some y) ty => do
    let fuel := 4 * ty.body.span.stop.offset + 1
    let ⟨sig, h⟩ ← (signatureIn s.visible fuel ty).toOption
    if ok : simpleAscii y then
      let shape := Shape.specification fuel h
      return .ok ⟨.spec x.val y sig (shape.map Subtype.val), .spec ok h shape⟩
    else return reject l "invalid specification ASCII name"
  | .value (.plain ts b) => aliasDefinition t s ts b
  | .value (.inline ts _) => some <| if active : selected t ts then binding l (.inline active)
      else reject l "inline binding not selected"
  | .value (.transform .all _) => some (binding l .transform)
  | .value (.transform ..) => some (reject l "lem_transform does not permit target options")
  | .directive (.flag ..) => some (.ok ⟨.ignore, .flag⟩)
  | .directive (.compileMessage _ p _) => some do
    let ⟨_, hk⟩ ← address s.visible .function p
    admin l (.message hk)
  | .directive (.termination _ p _) => some do
    let ⟨_, hk⟩ ← address s.visible .function p
    admin l (.termination hk)
  | .directive (.renameModule ..) => some (admin l .current)
  | .directive (.rename _ kind p _) => some do
    let ⟨_, hk⟩ ← address s.visible kind p
    admin l (.rename hk)
  | .directive (.asciiRep _ .function p name) => some do
    let ⟨_, hk⟩ ← address s.visible .function p
    if ok : simpleAscii name then admin l (.ascii hk ok)
    else reject l "invalid ASCII identifier"
  | .directive (.typeRep _ _ _ ⟨_, .backend ..⟩) =>
    some (reject l "foreign type requires a checked carrier interpretation")
  | .directive (.typeRep dst p xs rhs) => some (typeRepresentation t s dst p xs rhs)
  | .directive (.termRep dst .function p xs (.replacement e)) =>
    some (replacement t s dst p xs e)
  | .directive (.termRep _ .function _ _ .undefined) =>
    some (reject l "undefined representation")
  | .directive (.termRep dst .function p [] (.operator _ text)) => some do
    let ⟨k, hk⟩ ← address s.visible .function p
    if active : t == dst then
      if free : locked t s.visible p k = false then
        return ⟨.template k none 0 ⟨p.root.span, .backend text⟩,
          .template (.infixName active hk free)⟩
      else reject l "duplicate target representation"
    else reject l "target representation not selected"
  | .directive (.termRep _ .function _ (_ :: _) (.operator ..)) =>
    some (reject l "infix representation cannot bind arguments")
  | .directive (.termRep _ .function _ xs (.special fmt es)) =>
    some (reject l (if formatOK xs.length (.special fmt es) then
      "special format requires a checked interpretation" else "invalid special format"))
  | _ => none

end Silmaril.Logic.Lem.Directives.Linker
