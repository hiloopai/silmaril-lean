module

public import Silmaril.Logic.Lem.CrossTarget.Alternatives.Check
public import Silmaril.Logic.Lem.CrossTarget.Availability
public import Silmaril.Logic.Lem.CrossTarget.Identity

/-! # Locating an unselected ordinary definition in the typed program -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Private
open Elaboration
attribute [local instance] Elaboration.instDecidableEqSpan

/-- Keep the actual world immediately after an installation. -/
structure Anchor where
  scope : Scope
  decl : Surface.Decl
  pub : Publication
  world : World

def Anchor.job (a : Anchor) := Job.install a.scope a.decl a.pub
def Anchor.resume (a : Anchor) := a.scope.install a.pub a.decl.val

def codeAnchors {w v js} : Code w js v → List Anchor
  | .done .. => []
  | @Code.install _ _ s d p _ i _ rest => ⟨s, d, p, i.world⟩ :: codeAnchors rest
  | .claim _ rest | .defn _ _ _ _ rest => codeAnchors rest

def anchors {t reg w fs out v} : Files t reg w fs out v → List Anchor
  | .nil .. => []
  | .cons f tail => codeAnchors f.code ++ anchors tail

/-- Only jobless, inactive layout steps can intervene. The world stays
fixed, but reservations and hence lexical name resolution can change. -/
inductive Reach (t : Surface.Target) : Scope → List Surface.Decl → Scope → Surface.Span → Prop where
  | here {s x xs} : Reach t s (x :: xs) s x.span
  | skip {s x xs names v l} : active t x.val = false → reservations s x.val = some names →
      names.any s.aliases.contains = false → Reach t (s.advance (names.foldl Scope.reserve s)) xs v l → Reach t s (x :: xs) v l

def reach? (t : Surface.Target) (l : Surface.Span) (s : Scope) :
    (xs : List Surface.Decl) → Option {v // Reach t s xs v l}
  | [] => none
  | x :: xs =>
    if here : x.span = l then some ⟨s, here ▸ .here⟩
    else if off : active t x.val = false then
      match h : reservations s x.val with
      | none => none
      | some ys =>
        if free : ys.any s.aliases.contains = false then do
          let ⟨v, hv⟩ ← reach? t l (s.advance (ys.foldl Scope.reserve s)) xs
          return ⟨v, .skip off h free hv⟩
        else none
    else none

/-- The original prefix excludes the current declaration. -/
def prior (s : Scope) := s.block.take (s.block.length - s.remaining.length)

def preceding (s : Scope) (l : Surface.Span) := (prior s).any fun d => decide (d.span = l)

/-- No arbitrary type-only entry is a private implementation. Require
an adjacent OCaml printer with a nonempty qualified foreign name. -/
def printer (x : String) : Surface.DeclNode → Bool
  | .directive (.termRep .ocaml .function ⟨n, []⟩ [] (.replacement ⟨_, .backend token⟩)) =>
    n.val == x && (token.toList.splitOn '.').all (fun cs => Directives.simpleAscii (String.ofList cs))
  | _ => false

variable {ss : Sources} {t : Surface.Target}

structure Foreign (d : Spine t ss) (s : Scope) (k : Key) where
  site : SpecSite
  origin : site ∈ fileSpecs d.development.files
  owner : site.key = k
  localKey : site.scope.path = s.path
  sig : Signature
  typed : SpecifiesIn site.scope.visible site.spec sig
  published : site.publication.unavailable = some (site.name.val, site.alias?, sig)
  visible : s.visible.unavailable k = some sig.scheme
  earlier : preceding s site.span
  unique : (atSpan d.source.inputs site.span).length = 1
  rep : Surface.Decl
  adjacent : site.scope.remaining[1]? = some rep
  printed : printer site.name.val rep.val
  beforeBody : preceding s rep.span
  uniqueRep : (atSpan d.source.inputs rep.span).length = 1

def foreign? (d : Spine t ss) (s : Scope) (k : Key) (fuel : Nat) : Option (Foreign d s k) := do
  let some _ := s.visible.unavailable k | none
  (fileSpecs d.development.files).attach.findSome? fun ⟨a, ha⟩ => do
    if own : a.key = k ∧ a.scope.path = s.path then
      let some ⟨sig, h⟩ := (signatureIn a.scope.visible fuel a.spec).toOption | none
      match next : a.scope.remaining[1]? with
      | none => none
      | some rep =>
        if ok : a.publication.unavailable = some (a.name.val, a.alias?, sig) ∧
            s.visible.unavailable k = some sig.scheme ∧ preceding s a.span ∧
            (atSpan d.source.inputs a.span).length = 1 ∧ printer a.name.val rep.val ∧
            preceding s rep.span ∧ (atSpan d.source.inputs rep.span).length = 1 then
          return ⟨a, ha, own.1, own.2, sig, h, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1,
            rep, next, ok.2.2.2.2.1, ok.2.2.2.2.2.1, ok.2.2.2.2.2.2⟩
        else none
    else none

def visible (d : Spine t ss) (w : World) (hr : w.rules = some d.policy) (ns : Namespace) :
    Classes.Adapter.Inventory :=
  Classes.Adapter.inventory (d.classes.readNotes hr) ns

/-- Never expose a previous implementation of a nonrecursive subject.
The private checker does not need any saved expansion. -/
def hide (w : World) (k : Key) : World :=
  {w with lookup := fun x => if x = k ∨ x = Classes.Adapter.alternative k then none else w.lookup x
          bodyAt := fun _ => none
          inlineAt := fun _ => none}

def foreignNames (d : Spine t ss) (w : World) (s : Scope) (k : Key) (fuel : Nat)
    (x : Key) : Option (Entry Classes.Adapter.privateNames) :=
  if x = k ∨ x = Classes.Adapter.alternative k ∨ (w.lookup x).isSome ∨ (w.familyAt x).isSome then none
  else (foreign? d s x fuel).map fun (a : Foreign d s x) => ⟨a.sig.scheme, x⟩

/-- A syntax-only frame, with the same hooks, history and primitive basis.
Pointed carriers fill the private slots required by the World record. -/
def view (d : Spine t ss) (w : World) (s : Scope) (k : Key) (fuel : Nat) : World :=
  (hide w k).batch (foreignNames d w s k fuel)
    (letI := w.types; fun a _ δ => (a.body.denote δ).point)
    (fun [_] a _ δ => (a.body.denote δ).point)

/-- The same premise as an explicitly signed mixed class declaration.
Exactly the declared ordered dictionaries are in scope. -/
def TypedBody (d : Spine t ss) (w : World) (ctx : Classes.Adapter.Context) (s : Scope)
    (k : Key) (ps : List String) (q : Classes.Qualified) (rhs : Surface.Expr) (fuel : Nat) : Prop :=
  let v := view d w s k fuel
  (∃ rs, Classes.Adapter.Installed w ctx.factories rs) ∧
    ∃ (u : Core.Term v.frag q.ctx q.plain.body) (c : DeclPremise v.frag),
      Classes.Adapter.ChildOf s.visible ps (Classes.Adapter.slots q) rhs.val u c ∧ c.Lowered (w := v)

structure Body (d : Spine t ss) (k : Key) (l : Surface.Span) (rhs : Surface.Expr) where
  anchor : Anchor
  origin : anchor ∈ anchors d.development.files
  scope : Scope
  reached : Reach t anchor.resume anchor.scope.remaining.tail scope l
  unique : (atSpan d.source.inputs l).length = 1
  site : SpecSite
  specOrigin : site ∈ fileSpecs d.development.files
  owner : site.key = k
  localKey : site.scope.path = scope.path
  earlier : preceding scope site.span
  uniqueSpec : (atSpan d.source.inputs site.span).length = 1
  specRules : site.before.rules = some d.policy
  bodyRules : anchor.world.rules = some d.policy
  spec : Classes.Source.SignatureIn site.scope.visible
    ((visible d site.before specRules site.scope.visible).constraints site.scope.visible) site.spec
  unambiguous : TupleShape.clear spec.sig.result
  installed : profile anchor.world k = some (.value spec.qualified.lower)
  finalType : profile d.world k = some (.value spec.qualified.lower)
  fuel : Nat
  typed : TypedBody d anchor.world (visible d anchor.world bodyRules scope.visible).context scope
    k spec.sig.params spec.qualified rhs fuel

end Silmaril.Logic.Lem.CrossTarget.Private
