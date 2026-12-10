module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs

/-! # Declaration checking and lexically scoped expression obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

def moduleGroup (ns : Namespace) : (ps : List Surface.Path) →
    Check {ms // ModuleGroup ns ps ms}
  | [] => .ok ⟨[], .nil⟩
  | p :: ps => do
    let some ⟨m, h⟩ := ns.moduleAt (components p)
      | reject p.root.span s!"unknown module {repr (components p)}"
    let ⟨ms, hs⟩ ← moduleGroup ns ps
    return ⟨m :: ms, .cons h hs⟩

def action (fuel : Nat) (t : Surface.Target) (s : Scope) (span : Surface.Span)
    (d : Surface.DeclNode) : Check {r : Scope × List Job // Action t s d r.1 r.2} :=
  match h : active t d with
  | false => match d, h with
    | .claim _ _ x _, ht =>
      if fresh : x.val ∉ s.labels then
        .ok ⟨({s with labels := x.val :: s.labels}, []), .inactiveClaim ht fresh⟩
      else reject x.span s!"duplicate claim label {repr x.val}"
    | d, ht =>
      match hx : inactiveBindings d with
      | none => reject span "unsupported bindings in inactive declaration"
      | some xs =>
        if ok : xs.any s.aliases.contains = false then
          .ok ⟨(xs.foldl Scope.reserve s, []), .inactive ht hx ok⟩
        else reject span "inactive binding clashes with an ASCII alias"
  | true => match d, h with
    | .modules a paths, _ => do
      let ⟨ms, hm⟩ ← moduleGroup s.visible paths
      return ⟨(s.useModules a ms, []), .modules hm⟩
    | .moduleAlias x p, _ =>
      if fresh : x.val ∉ s.modules then
        match s.visible.moduleAt (components p) with
        | some ⟨m, hm⟩ => .ok ⟨(s.putModule x.val m, []), .alias fresh hm⟩
        | none => reject p.root.span s!"unknown module {repr (components p)}"
      else reject x.span s!"duplicate module {repr x.val}"
    | .spec x ascii ty, _ =>
      if fresh : s.available x.val then
        if ok : s.validAlias x.val ascii then do
          let ⟨sig, hs⟩ ← signature fuel ty
          return ⟨(s.specify x.val ascii sig, []), .spec fresh ok hs⟩
        else reject x.span "invalid or conflicting ASCII alias"
      else reject x.span s!"duplicate or late signature for {repr x.val}"
    | .value (.plain _ b), ht =>
      match hb : bindingRhs b with
      | none => reject span "unsupported definition pattern"
      | some (x, rhs) =>
        if fresh : x.val ∉ s.defined then
          if ok : x.val ∉ s.aliases then
            let job := Job.definition (s.key x.val) s.visible (s.pending.lookup x.val) rhs
            .ok ⟨(s.bind x.val, [job]), .value ht hb fresh ok⟩
          else reject x.span "definition clashes with an ASCII alias"
        else reject x.span s!"duplicate active definition of {repr x.val}"
    | .claim k _ x e, ht =>
      if fresh : x.val ∉ s.labels then
        let job := Job.claim (s.key x.val) s.visible k e
        .ok ⟨({s with labels := x.val :: s.labels}, [job]), .claim ht fresh⟩
      else reject x.span s!"duplicate claim label {repr x.val}"
    | .value _, _ => reject span "unsupported recursive, inline or transformation binding"
    | .types _, _ => reject span "unsupported type declaration"
    | .relations .., _ => reject span "unsupported inductive relation"
    | .classDef .., _ | .instanceDef .., _ => reject span "unsupported class or instance"
    | .directive _, _ | .backendModules .., _ => reject span "unsupported active backend directive or import"
    | .moduleDef .., _ => reject span "expected an atomic declaration"

def layout (target : Surface.Target) (origin : Surface.Span) :
    Nat → (s : Scope) → (ds : List Surface.Decl) →
    Check {r : Scope × List Job // Layout target s ds r.1 r.2}
  | 0, _, _ => reject origin "declaration depth exhausted"
  | _+1, s, [] =>
    match h : s.pending with
    | [] => .ok ⟨(s, []), .done h⟩
    | (x, _) :: _ => reject origin s!"no active definition for {repr (s.key x)}"
  | fuel+1, s, ⟨_, .moduleDef x body⟩ :: ds =>
    if fresh : x.val ∉ s.modules then do
      let ⟨(inner, xs), hb⟩ ← layout target x.span fuel (s.enter x.val) body
      let ⟨(out, ys), hr⟩ ← layout target origin fuel (s.leave x.val inner) ds
      return ⟨(out, xs ++ ys), .nest fresh hb hr⟩
    else reject x.span s!"duplicate module {repr x.val}"
  | fuel+1, s, d :: ds => do
    let ⟨(mid, xs), hd⟩ ← action fuel target s d.span d.val
    let ⟨(out, ys), hr⟩ ← layout target origin fuel mid ds
    return ⟨(out, xs ++ ys), .step hd hr⟩

end Silmaril.Logic.Lem.Elaboration
