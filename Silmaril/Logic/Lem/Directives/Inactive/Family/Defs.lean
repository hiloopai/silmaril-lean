module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Source

/-! # Excluded alternatives for an entire numeric family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Family
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target} {d : Spine t ss} {path : Key} {l : Surface.Span}

/-- The two forms differ in the dictionary assumptions available inside the RHS. -/
inductive Input where
  | inline (ts : Surface.Targets) (b : Surface.Binding Surface.Expr)
  | rep (dst : Surface.Target) (p : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr)

def Input.needs (q : Numeric.Adapter.Constrained.Signature) : Input → List (Classes.Requirement q.plain.params.types.length)
  | .inline .. => q.needs
  | .rep .. => []

def primaryKey (d : Spine t ss) (path : Key) (x : String) : Key :=
  primary (specAliases d.source.inputs ++ d.jobs.flatMap jobAliases) (path ++ [x])

inductive Operand (a : Inactive.Site d path l) : Input → Key → Nat → Surface.Expr → Prop where
  | inline {ts b x rhs k fresh} : selected t ts = false → bindingRhs b = some (x, rhs) →
      Linker.Destination a.scope x k fresh → k = primaryKey d path x.val →
      Linker.formalsOK a.scope.visible (Linker.paramsOf b) →
      Operand a (.inline ts b) k (Linker.paramsOf b).length rhs
  | rep {dst p xs e k} : (t == dst) = false →
      Linker.TemplateAt dst a.scope (.directive (.termRep dst .function p xs (.replacement e)))
        k none xs.length (curry (xs.map variablePattern) e) →
      Operand a (.rep dst p xs e) k xs.length (curry (xs.map variablePattern) e)

structure Request (a : Inactive.Site d path l) (u : Input) where
  key : Key
  count : Nat
  rhs : Surface.Expr
  origin : Operand a u key count rhs

def request (a : Inactive.Site d path l) : (u : Input) → Check (Request a u)
  | .inline ts b => do
    match body : bindingRhs b with
    | none => reject l "unsupported family inline binder"
    | some (x, rhs) =>
      let ⟨(k, _), hk⟩ ← Linker.destination a.scope x
      if h : selected t ts = false ∧ k = primaryKey d path x.val ∧ Linker.formalsOK a.scope.visible (Linker.paramsOf b) then
        return ⟨k, _, rhs, .inline h.1 body hk h.2.1 h.2.2⟩
      else reject l "invalid excluded family inline"
  | .rep dst p xs e => do
    let ⟨k, hk⟩ ← Linker.address a.scope.visible .function p
    if h : (t == dst) = false ∧ distinct (xs.map variablePattern) ∧
        Linker.locked dst a.scope.visible p k = false then
      return ⟨k, _, _, .rep h.1 (.replacement (by cases dst <;> rfl) hk h.2.1 h.2.2)⟩
    else reject l "invalid excluded family representation"


def context (a : Inactive.Site d path l) := Numeric.Adapter.Constrained.site d.classes d.qualifiedPart a.rules

/-- A qualified profile must come from the frozen constraint table.
For an ordinary signature, only its two parameter lists and ranges
are used. All cases require the exact lowered profile. -/
inductive Original (a : Inactive.Site d path l) (k : Key) : Numeric.Adapter.Constrained.Signature → Prop where
  | qualified {q} : (context a).table.lookup k = some q → Original a k q
  | plain {o sig} : (context a).table.lookup k = none → o ∈ fileSpecs d.development.files →
      o.key = k → (o.span.start.file = l.start.file → o.span.stop.offset ≤ l.start.offset) →
      Numeric.Source.SpecifiesIn o.scope.visible o.spec sig → Original a k ⟨sig, []⟩

def original (a : Inactive.Site d path l) (k : Key) (fuel : Nat) :
    Check {q // Original a k q} :=
  match note : (context a).table.lookup k with
  | some q => .ok ⟨q, .qualified note⟩
  | none => do
    let some o := (fileSpecs d.development.files).attach.find? (fun x => x.val.key == k)
      | reject l "family alternative needs a declared signature"
    if name : o.val.key = k ∧ (o.val.span.start.file = l.start.file → o.val.span.stop.offset ≤ l.start.offset) then
      let ⟨sig, proof⟩ ← Numeric.Source.signatureIn o.val.scope.visible fuel o.val.spec
      return ⟨⟨sig, []⟩, .plain note o.property name.1 name.2 proof⟩
    else reject l "mismatched family specification"

def Prior (a : Inactive.Site d path l) (k : Key) (q : Numeric.Adapter.Constrained.Signature) : Prop :=
  (a.world.familyAt k).map Numeric.Family.profile = some q.lower.profile ∨
    (k = a.scope.key (k.getLastD "") ∧ a.scope.pendingFamilies.lookup (k.getLastD "") = some q.lower)

open Numeric.Adapter.Constrained (resolution locals)

/-- Ordinary inline parameters are patterns. A representation instead
has explicit names and a single operand, as on the active path. -/
def Input.Checked {w} (c : Numeric.Adapter.Constrained.Scope w) (q : Numeric.Adapter.Constrained.Signature)
    (closed : Surface.Expr) : Input → Type
  | .inline .. => Numeric.Source.CheckedIn (resolution c (s := q.plain) q.needs)
      (locals [] q.needs) closed.val q.plain.scheme.body
  | .rep _ _ xs e => Linker.Sized.Operand (resolution c (s := q.plain) ⟨[]⟩) xs e

def Input.term {w} {c : Numeric.Adapter.Constrained.Scope w} {q : Numeric.Adapter.Constrained.Signature}
    {closed : Surface.Expr} : (u : Input) → u.Checked c q closed →
      Linker.Sized.Code w.frag q.plain (locals [] (u.needs q)) q.plain.scheme.body
  | .inline .., b => b.term
  | .rep .., b => b.term

structure Body (d : Spine t ss) (path : Key) (l : Surface.Span) (u : Input) where
  site : Inactive.Site d path l
  source : Request site u
  pureLem : Replacement.quoted source.rhs = false
  sig : Numeric.Adapter.Constrained.Signature
  origin : Original site source.key sig
  prior : Prior site source.key sig
  finalType : declared d.development source.key = some (.family sig.lower.profile)
  arity : source.count ≤ Directives.arity (sig.plain.scheme.body.erase (fun _ => 0))
  clear : TupleShape.clear (sig.plain.scheme.body.erase (fun _ => 0))
  inhabited : ∃ ν, Numeric.Satisfies sig.plain.scheme.ranges ν
  scope : Numeric.Adapter.Constrained.Scope site.world
  scope_ok : scope.visible = site.scope.visible ∧ scope.ctx = site.info.context ∧ scope.table = (context site).table
  checked : u.Checked scope sig source.rhs

def Body.term {u} (b : Body d path l u) := u.term b.checked

end Silmaril.Logic.Lem.Directives.Inactive.Family
