module

public import Silmaril.Logic.Lem.Elaboration.Layout.Trace

/-! # Declaration checking and lexically scoped expression obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- Module lookup in Lem reports the last component, even when a prefix is missing. -/
def unknownModule (p : Surface.Path) : Surface.Diagnostic :=
  ⟨(p.rest.getLast?.getD p.root).span, s!"unknown module {repr (components p)}"⟩

def moduleGroup (ns : Namespace) : (ps : List Surface.Path) →
    Check {ms // ModuleGroup ns ps ms}
  | [] => .ok ⟨[], .nil⟩
  | p :: ps => do
    let some ⟨m, h⟩ := ns.moduleAt (components p)
      | .error (unknownModule p)
    let ⟨ms, hs⟩ ← moduleGroup ns ps
    return ⟨m :: ms, .cons h hs⟩

/-- A whole RHS can justify an unsigned export. This freezes only
grouping metadata. The declaration still has to lower in its original
scope and a signed job retains the key from its preceding val. -/
def Shape.ascribedKey (fuel : Nat) (s : Scope) (x : String) (e : Surface.ExprNode) :
    Option {k // s.pending.lookup x = none ∧ Shape.Ascribed s.visible e k} :=
  match h : ascription e with
  | none => none
  | some t =>
    if bare : s.pending.lookup x = none then do
      let ps := annotationParams e
      let ⟨a, _⟩ ← (lowerTypeIn s.visible ps fuel t).toOption
      guard (!TupleShape.clear a)
      let ⟨k, hk⟩ ← annotation s.visible ps fuel t a
      return ⟨⟨⟨ps.length, a⟩, k⟩, bare, t, a, h, k, hk, rfl⟩
    else none

def action (fuel : Nat) (t : Surface.Target) (s : Scope) (span : Surface.Span)
    (d : Surface.DeclNode) : Check {r : Scope × List Job // Action t s d r.1 r.2} :=
  match h : active t d with
  | false => match d, h with
    | .value (.transform ..), _ => reject span "lem_transform does not permit target options"
    | .claim _ _ x _, ht =>
      if fresh : x.val ∉ s.labels then
        .ok ⟨((s.advance {s with labels := x.val :: s.labels}), []), .inactiveClaim ht fresh⟩
      else reject x.span s!"duplicate claim label {repr x.val}"
    | d, ht =>
      match hx : reservations s d with
      | none => reject span "unsupported bindings in inactive declaration"
      | some xs =>
        if ok : xs.any s.aliases.contains = false then
          .ok ⟨(s.advance (xs.foldl Scope.reserve s), []), .inactive ht hx ok⟩
        else reject span "inactive binding clashes with an ASCII alias"
  | true => match d, h with
    | .modules a paths, _ => do
      let ⟨ms, hm⟩ ← moduleGroup s.visible paths
      return ⟨(s.useModules a ms, []), .modules hm⟩
    | .moduleAlias x p, _ =>
      match s.visible.moduleAt (components p) with
      | none => .error (unknownModule p)
      | some ⟨m, hm⟩ =>
        if fresh : x.val ∉ s.modules then .ok ⟨(s.putModule x.val m, []), .alias fresh hm⟩
        else reject x.span s!"duplicate module {repr x.val}"
    | .spec x ascii ty, _ =>
      if fresh : s.available x.val then
        if ok : s.validAlias x.val ascii then do
          if enabled : s.adapted then
            let ⟨sig, hs⟩ ← signatureIn s.visible fuel ty
            let shape := Shape.specification fuel hs
            let key := shape.map fun z => Shape.Binding.mk sig.scheme z.val
            return ⟨(s.specify x.val ascii sig (some ty.body) key, []), .scopedSpec enabled fresh ok hs shape⟩
          let ⟨sig, hs⟩ ← signature fuel ty
          let shape := Shape.specification fuel hs
          let key := shape.map fun z => Shape.Binding.mk sig.scheme z.val
          return ⟨(s.specify x.val ascii sig (some ty.body) key, []), .spec fresh ok hs shape⟩
        else reject x.span "invalid or conflicting ASCII alias"
      else reject x.span s!"duplicate or late signature for {repr x.val}"
    | .value (.plain _ b), ht =>
      match hb : bindingRhs b with
      | none => reject span "unsupported definition pattern"
      | some (x, rhs) =>
        if fresh : x.val ∉ s.defined then
          if ok : x.val ∉ s.aliases then do
            if let some ty := s.pendingTypes.lookup x.val then checkTupleShape fuel ty rhs
            let job := Job.definition (s.key x.val) s.visible (s.pending.lookup x.val) rhs
            let shape := Shape.ascribedKey fuel s x.val rhs.val
            .ok ⟨(_, [job]), .value ht hb fresh ok shape⟩
          else reject x.span "definition clashes with an ASCII alias"
        else reject x.span s!"duplicate active definition of {repr x.val}"
    | .claim k _ x e, ht =>
      if fresh : x.val ∉ s.labels then
        let job := Job.claim (s.key x.val) s.visible k e
        .ok ⟨((s.advance {s with labels := x.val :: s.labels}), [job]), .claim ht fresh⟩
      else reject x.span s!"duplicate claim label {repr x.val}"
    | .value _, _ => reject span "unsupported recursive, inline or transformation binding"
    | .types _, _ => reject span "unsupported type declaration"
    | .relations .., _ => reject span "unsupported inductive relation"
    | .classDef .., _ | .instanceDef .., _ => reject span "unsupported class or instance"
    | .directive _, _ | .backendModules .., _ => reject span "unsupported active backend directive or import"
    | .moduleDef .., _ => reject span "expected an atomic declaration"

local instance : DecidableEq Surface.Position := fun x y =>
  decidable_of_iff (x.file = y.file ∧ x.offset = y.offset ∧ x.line = y.line ∧ x.column = y.column)
    (by cases x; cases y; simp)

local instance : DecidableEq Surface.Span := fun x y =>
  decidable_of_iff (x.start = y.start ∧ x.stop = y.stop) (by cases x; cases y; simp)

abbrev Planner := Surface.Target → Scope → Surface.Decl → Option (Check Publication)

def actionWith (plan : Planner) (fuel : Nat) (t : Surface.Target) (s : Scope)
    (d : Surface.Decl) : Check {r : Scope × List Job // Action t s d.val r.1 r.2} := do
  if enabled : s.adapted then
    if onTarget : active t d.val then
      if eligible : adaptable d.val then
        if let some result := plan t s d then
          let p ← result
          if valid : p.valid s then
            if names : p.matchesSpec d.val then
              let checked ← Unavailable.validate t s d p
              if here : (s.remaining.head?.map (·.span)).getD d.span = d.span then
                return ⟨(s.install p d.val, [.install s d p]), .install enabled onTarget eligible valid names checked.down here⟩
              else reject d.span "adapter declaration outside its source position"
            else reject d.span "pending signature changes a source name or ASCII spelling"
          else reject d.span "conflicting or malformed adapter publication"
  action fuel t s d.span d.val

def traceLayout (plan : Planner) (target : Surface.Target) (origin : Surface.Span) :
    Nat → (s : Scope) → (ds : List Surface.Decl) →
    Check (Traced target s ds)
  | 0, _, _ => reject origin "declaration depth exhausted"
  | _+1, s, [] =>
    match h : s.pending with
    | [] =>
      match hf : s.pendingFamilies with
      | [] =>
        match hu : s.pendingUndefined with
        | [] => .ok ⟨⟨(s, []), .done h hf hu⟩, [], .done⟩
        | (x, _) :: _ => reject origin s!"missing undefined representation for {repr (s.key x)}"
      | (x, _) :: _ => reject origin s!"no active numeric family definition for {repr (s.key x)}"
    | (x, _) :: _ => reject origin s!"no active definition for {repr (s.key x)}"
  | fuel+1, s, ⟨_, .moduleDef x body⟩ :: ds => do
    let ⟨⟨(inner, xs), hb⟩, bs, tb⟩ ← traceLayout plan target x.span fuel (s.enter x.val body) body
    if fresh : x.val ∉ s.modules then
      let ⟨⟨(out, ys), hr⟩, rs, tr⟩ ← traceLayout plan target origin fuel (s.leave x.val inner) ds
      return ⟨⟨(out, xs ++ ys), .nest fresh hb hr⟩, bs ++ rs, .nest tb tr⟩
    else reject x.span s!"duplicate module {repr x.val}"
  | fuel+1, s, d :: ds => do
    let ⟨(mid, xs), hd⟩ ← actionWith plan fuel target s d
    let ⟨⟨(out, ys), hr⟩, rs, tr⟩ ← traceLayout plan target origin fuel mid ds
    return ⟨⟨(out, xs ++ ys), .step hd hr⟩, recordSite target s d rs, .step hd tr⟩

def layoutWith (plan : Planner) (target : Surface.Target) (origin : Surface.Span)
    (fuel : Nat) (s : Scope) (ds : List Surface.Decl) :
    Check {r : Scope × List Job // Layout target s ds r.1 r.2} :=
  (traceLayout plan target origin fuel s ds).map Traced.selected

def layout := layoutWith (fun _ _ _ => none)

end Silmaril.Logic.Lem.Elaboration
