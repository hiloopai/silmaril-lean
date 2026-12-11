module

public import Silmaril.Logic.Lem.Directives.Refactoring.Variants
public import Silmaril.Logic.Lem.CrossTarget.Agreement.Check

/-! # Re-link the actual output with the same Standard interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring

open Core Elaboration CrossTarget
variable {t : Surface.Target} {ss ps : Sources}

section
attribute [local irreducible] Standard.Prepared.rules

/-- Two independent source developments. Neither can resolve a name
from the other. Both retain the exact parses and installation histories. -/
structure Relinked (t : Surface.Target) (ss ps : Sources) where
  original : Standard.Linked t ss
  processed : SourceDevelopmentWith original.prepared.rules original.prepared.types ps

end

def relink (src : Standard.Linked t ss) (ps : Sources) : Check (Relinked t ss ps) :=
  (linkSourcesWith src.prepared.rules src.prepared.types src.prepared.hooks ps).map (Relinked.mk src)

def link (t : Surface.Target) (ss ps : Sources) (profile : Standard.Profile t := {}) :
    Check (Relinked t ss ps) :=
  (Standard.linkSources t ss (profile := profile)).bind (relink · ps)

namespace Relinked
variable (b : Relinked t ss ps)

abbrev before := b.original.development
abbrev after := b.processed.development

abbrev Common := {u // AgreesOn u b.before.world b.after.world}

/-- Typed constructor pairs are recovered from both actual declarations.
The second source uses the same carrier preparation but fresh symbols. -/
def constructors : List (Compound.Pair b.before.world b.after.world) :=
  Variants.published b.original ⟨b.original.prepared, b.processed⟩
    (b.before.files.extension.types_eq.trans b.after.files.extension.types_eq.symm)

/-- Unchanged definitions can use the existing dependency-chain checker.
No agreement of scopes across the two source texts is assumed. -/
def shared? (keys : List Key) (fuel := 512) : Option b.Common := do
  let ⟨u, chain⟩ ← Scheduling.Isolation.shared? World.initial b.before.files.jobs
    b.before.world b.after.world keys fuel
  have hl : b.before.world.rules.isSome := by rw [b.before.files.extension.rules_eq]; rfl
  have hr : b.after.world.rules.isSome := by rw [b.after.files.extension.rules_eq]; rfl
  have types := b.before.files.extension.types_eq.trans b.after.files.extension.types_eq.symm
  return ⟨u, (AgreesOn.initial hl hr types).extend hl hr chain⟩

/-- Check a pair of public paths, which may denote different keys. Keep
evidence about both lookups, the common source grouping and the meaning. -/
structure Values (p q : Key) (s : Scheme) where
  left : Shallow.Value b.before p s
  right : Shallow.Value b.after q s
  shape : Shape.Scheme s
  leftShape : Shape.originalScheme (publicNames b.before.exports) left.key s = some shape
  rightShape : Shape.originalScheme (publicNames b.after.exports) right.key s = some shape
  same : left.apply = right.apply

/-- Recover the output symbol at its own scheme body. Only the number
of type parameters must agree for this lookup. -/
def outputValue? (q : Key) (n : Nat) : Option (Σ a : Ty n, Shallow.Value b.after q ⟨n, a⟩) := do
  let k ← ((publicNames b.after.exports).resolve default q).toOption
  match h : b.after.world.lookup k.val with
  | none => none
  | some ⟨⟨m, a⟩, c⟩ =>
    if eq : m = n then by subst m; exact some ⟨a, k.val, k.property, c, h⟩
    else none

/-- A successful certificate covers the entire function at every assignment.
A shared chain is optional. Expansion works across renamings. -/
def value? (p q : Key) (s : Scheme) (shared : Option b.Common := none) : Option (b.Values p q s) := do
  let x ← Shallow.value? b.before p s
  let ⟨c, y⟩ ← b.outputValue? q s.arity
  if h : c = s.body then
    let z : Shallow.Value b.after q ⟨s.arity, s.body⟩ :=
      ⟨y.key, y.resolves, h ▸ y.symbol, by subst c; exact y.found⟩
    match l : Shape.originalScheme (publicNames b.before.exports) x.key s with
    | none => none
    | some shape =>
      if r : Shape.originalScheme (publicNames b.after.exports) y.key s = some shape then
        if let some u := shared then
          if let some eq := u.property.value? x z then
            return ⟨x, z, shape, l, r, eq_of_heq eq.down⟩
        let e := b.before.files.extension
        let f := b.after.files.extension
        if let some ⟨ok⟩ := compareAt? (Γ := Fin.elim0) e f
            (Indreln.Binders.global (n := s.arity) x.symbol) (Indreln.Binders.global y.symbol) h then
          return ⟨x, z, shape, l, r, by unfold z; subst c; exact ok.symbols⟩
        let pairs := b.constructors
        guard (!pairs.isEmpty)
        let eq ← Variants.symbols? e f pairs x.symbol z.symbol
        return ⟨x, z, shape, l, r, eq.down⟩
      else none
  else none

/-- Evidence for the actual sentences, including their kind and contexts. -/
structure Claims (p q : Key) where
  left : Shallow.NamedObligation b.before p
  right : Shallow.NamedObligation b.after q
  kind : left.claim.kind = right.claim.kind
  same : Corresponds b.before.files.extension b.after.files.extension left.claim.sentence right.claim.sentence

theorem obligation_eq {w : World} {c : Obligation w} {x : Claim w}
    (h : c.concrete? = some x) : x.obligation = c := by
  obtain ⟨k, i, src, ns, o, body, f⟩ := c
  cases body <;> cases h
  rfl

def closed? (x : Claim b.before.world) (y : Claim b.after.world) (shared : Option b.Common) :
    Option (PLift (x.run = y.run)) := do
  if let some u := shared then
    if let some eq := u.property.claim? x y then return eq
  let ⟨ok⟩ ← compare? b.before.files.extension b.after.files.extension x.term y.term
  return ⟨ok.claims⟩

/-- Fresh constructors can occur in the matrix of either kind of claim. -/
def represented? (p : Sentence b.before.world.frag) (q : Sentence b.after.world.frag) (passes := 2) :
    Option (PLift (Corresponds b.before.files.extension b.after.files.extension p q)) := do
  let e := b.before.files.extension
  let f := b.after.files.extension
  let pairs := b.constructors
  guard (!pairs.isEmpty)
  let base := Variants.imports e f (Compound.expand b.before.world p.body passes)
  let eq ← Compound.sentence? (pairs ++ base) (e.types_eq.trans f.types_eq.symm) p q passes
  return ⟨.represented eq.down⟩

/-- For concrete claims the dependency-chain check can avoid unfolding.
Otherwise compare the universally closed matrices without running them. -/
def claim? (p q : Key) (shared : Option b.Common := none) : Option (b.Claims p q) :=
  if l : (b.before.obligation? p).isSome then
    if r : (b.after.obligation? q).isSome then
      let x := Shallow.namedObligation b.before p l
      let y := Shallow.namedObligation b.after q r
      letI : DecidableEq Surface.ClaimKind := fun a b => by
        cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse nofun
      if kind : x.claim.kind = y.claim.kind then
        let direct : Option (b.Claims p q) :=
          match a : x.claim.concrete?, c : y.claim.concrete? with
          | some l, some r => (b.closed? l r shared).map fun eq =>
              ⟨x, y, kind, by rw [← obligation_eq a, ← obligation_eq c]; exact .closed eq.down⟩
          | none, none =>
              (sentences? b.before.files.extension b.after.files.extension x.claim.sentence y.claim.sentence).map
                fun ok => ⟨x, y, kind, ok.down⟩
          | _, _ => none
        direct <|> (b.represented? x.claim.sentence y.claim.sentence).map fun ok => ⟨x, y, kind, ok.down⟩
      else none
    else none
  else none

end Relinked
end Silmaril.Logic.Lem.Directives.Refactoring
