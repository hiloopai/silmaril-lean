module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Check
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked

/-! # Scoped proposals and checked readback of an exact Lem translation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape
open Core Elaboration Expression
open Elaboration.Shape (Locals sourceScheme)
variable {w : World} {ns : Namespace} {ps ls : List String} {X Y : Forms ps}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

/-- Ordinary and scoped profiles share the same proposals and terms. -/
abbrev At (w : World) (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag) :=
  (q : Site ps) → Locals q.ctx → (t : q.Code w.frag) → Option (Read.Proposal w code ok q t)

def At.lift (p : Read.Proposer w code ok) : At w code ok := fun q _ => p q

def At.sum {other : Handler Y (Site.Code w.frag)} {cond : Condition Y w.frag}
    (p : At w code ok) (r : At w other cond) : At w (code.sum other) (ok.sum cond) :=
  fun q δ t => (p q δ t).map Read.Proposal.left <|> (r q δ t).map Read.Proposal.right

/-- Anticipate the scope of the body visited by Read.basic. New
unknown slots cannot inherit a shadowed key. These are hints only. -/
def beneath (ns : Namespace) (guess : Hint ps) (fuel : Nat) (δ : Locals Γ)
    (expected : Option (Ty ps.length)) : Surface.ExprNode → {a : Ty ps.length} → Term w.frag Γ a →
      (q : Site ps) → Locals q.ctx × Option (Ty ps.length)
  | .letIn binding _, _, .app (a := d) (.lam _) _, q =>
    match bindingRhs binding with
    | none => (δ.forward q.locals q.ctx, none)
    | some (x, rhs) =>
      let key := guess ⟨ls, Γ, rhs.val, d⟩ δ
      if q.locals = x.val :: ls then
        ((δ.push d key).forward (ls := x.val :: ls) q.locals q.ctx, expected)
      else (δ.forward q.locals q.ctx, key.map Subtype.val)
  | .lambda (p :: _) _, _, .lam (a := d) _, q =>
    match simple p with
    | none => (δ.forward q.locals q.ctx, none)
    | some (name, _) =>
      let (domain, result) := match expected with
        | some (.arr x y) => (some x, some y)
        | _ => (none, none)
      let k := ((Elaboration.Shape.domainKey ns ps fuel p d domain).toOption.join) <|> Elaboration.Shape.recover d
      ((δ.push d k).forward (ls := name.val :: ls) q.locals q.ctx, result)
  | .app f _, b, .app (a := d) _ _, q =>
    -- An ordinary receiver can determine a callback's unannotated
    -- domain. The shape pass checks both the function and its argument.
    let input := if (d matches .arr ..) && !TupleShape.clear d && q.type == d then
      ((guess ⟨ls, Γ, f.val, .arr d b⟩ δ).bind Check.arrow?).map (·.1.val)
    else none
    (δ.forward q.locals q.ctx, input)
  | .typed _ t, a, _, q =>
    (δ.forward q.locals q.ctx, (Elaboration.Shape.ascribedKey? ns ps fuel t a).map fun k => k.val.val)
  | .paren _, _, _, q | .block _, _, _, q | .ite .., _, _, q =>
    (δ.forward q.locals q.ctx, expected)
  | _, _, _, q => (δ.forward q.locals q.ctx, none)

/-- Reuse the term reader's exact decompositions, adding tentative
keys at binder boundaries. The final shape pass checks them afresh. -/
def propose (ns : Namespace) (guess : Hint ps) (ext : At w code ok) : Nat →
    (q : Site ps) → Locals q.ctx → Option (Ty ps.length) → (t : q.Code w.frag) →
    Option (Read.Result w ns code ok q.locals q.ctx q.node t)
  | 0, _, _, _, _ => none
  | n+1, q, δ, expected, t =>
    let go : Read.Reader w ns code ok := fun ls Γ e {a} body =>
      let child := ⟨ls, Γ, e, a⟩
      let inputs := beneath (w := w) (ls := q.locals) ns guess (n+1) δ expected q.node t child
      propose ns guess ext n child inputs.1 inputs.2 body
    Read.basic (n+1) go q.locals q.ctx q.node t <|> Read.constructors go q.locals q.ctx q.node t <|>
      (ext q δ t).bind (·.read? go)

variable {R : Rule X} {e : Surface.ExprNode}

/-- Success includes both term equality and full source-key tracking. -/
def read? (ns : Namespace) (guess : Hint ps) (ext : At w code ok) (plan : Plan R) (fuel : Nat)
    (q : Site ps) (δ : Locals q.ctx) (k : TupleShape.Key q.type) (t : q.Code w.frag) :
    Option {u : Read.Result w ns code ok q.locals q.ctx q.node t //
      Tracks (sourceScheme w ns) R u.tree δ k} := do
  let u ← propose ns guess ext fuel q δ (some k.val) t
  let some h := check? (sourceScheme w ns) guess plan fuel u.tree δ k | none
  return ⟨u, h.down⟩

variable {target : Surface.Target} {reg : Registry} {start : World} {files : List Surface.File}
    (b : Build target reg start files) (path : Key) (sig : Elaboration.Signature)
    {forms : Namespace → Forms sig.params}
    (emit : ∀ ns, Handler (forms ns) (Site.Code b.world.frag))
    (ready : ∀ ns, Condition (forms ns) b.world.frag) (rules : ∀ ns, Rule (forms ns))

/-- The original job, saved term and shape certificate refer to the
same canonical definition, namespace and substitution. -/
structure Definition where
  saved : Read.Definition b path sig emit ready
  key : Elaboration.Shape.Scheme sig.scheme
  declared : sourceScheme b.world saved.ns saved.value.key sig.scheme = some key
  tracks : Tracks (sourceScheme b.world saved.ns) (rules saved.ns) saved.result.tree (.empty _) key

def definition? (guess : Namespace → Hint sig.params)
    (ext : ∀ ns, At b.world (emit ns) (ready ns)) (plan : ∀ ns, Plan (rules ns)) (fuel : Nat) :
    Option (Definition b path sig emit ready rules) := do
  let u ← Read.definitionWith? b path sig emit ready fun name ns ls Γ e {a} t =>
    propose ns (guess ns) (ext ns) fuel ⟨ls, Γ, e, a⟩ (.empty Γ)
      ((sourceScheme b.world ns name sig.scheme).map Subtype.val) t
  match eq : sourceScheme b.world u.ns u.value.key sig.scheme with
  | none => none
  | some k =>
    let some h := check? (sourceScheme b.world u.ns) (guess u.ns) (plan u.ns) fuel u.result.tree (.empty _) k | none
    return ⟨u, k, eq, h.down⟩

end Silmaril.Logic.Lem.Reconstruction.Shape
