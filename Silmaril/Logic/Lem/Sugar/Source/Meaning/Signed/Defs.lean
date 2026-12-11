module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read

/-! # Tracing local grouping inside an original signed query -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
open Core Elaboration Reconstruction.Expression

/-- The original jobs determine the eligible signatures. Both the job
and the reader must see the same key at the same plain scheme. -/
structure Header (jobs : List Job) (file : String) (ns : Namespace) (ps : List String) where
  name : Key
  visible : Namespace
  rhs : Surface.Expr
  result : Ty ps.length
  key : TupleShape.Key result
  job : Job.definition name visible (some ⟨ps, result⟩) rhs ∈ jobs
  source : rhs.span.start.file = file
  original : visible.schemeKey name ⟨ps.length, result⟩ = some key
  current : ns.schemeKey name ⟨ps.length, result⟩ = some key

variable {jobs : List Job} {file : String} {ps : List String} {w : World} {ns : Namespace}

abbrev Scope (ps : List String) := Shape.DoScope ps.length

/-- An unrestricted variable hides older names but supplies no grouping. -/
def freshSlot (s : Scope ps) (name : String) (a : Ty ps.length) : Scope ps :=
  ⟨name :: s.names, s.ctx.push a, s.keys.push a none⟩

/-- Each restricted input uses the shared projected-domain judgment
in the preceding scope. No unbounded slot may be skipped. -/
inductive Inputs (w : World) (ns : Namespace) (ps : List String) :
    Scope ps → List (Surface.Binder Surface.Expr) → Scope ps → Prop where
  | nil {s} : Inputs w ns ps s [] s
  | name {s x a bs v} : Inputs w ns ps (freshSlot s x.val a) bs v → Inputs w ns ps s (.name x :: bs) v
  | bound {s p isList src t bs v} :
      Shape.DomainScope w ns ps [Shape.restriction isList p src] s t →
      t.names = (Shape.patternNames p).reverse ++ s.names →
      Inputs w ns ps t bs v → Inputs w ns ps s (Shape.restriction isList p src :: bs) v

/-- Only positions preserving the lexical environment. Infix syntax
visits exactly the virtual application used by the ordinary reader. -/
def operands : Surface.ExprNode → List Surface.ExprNode
  | .paren x | .block x | .typed x _ => [x.val]
  | .app f x => [f.val, x.val]
  | .binop x op y => [operatorApp x op y]
  | .ite c t f => [c.val, t.val, f.val]
  | .letIn b _ => ((bindingRhs b).map (·.2.val)).toList
  | _ => []

/-- A path from a signed job. The flag records crossing a quantifier
or comprehension. Only leading formals consume the signature. -/
inductive Path (w : World) (h : Header jobs file ns ps) :
    Scope ps → Option (Ty ps.length) → Bool → Surface.ExprNode → Prop where
  | root : Path w h ⟨[], Fin.elim0, .empty _⟩ (some h.key.val) false h.rhs.val
  | formal {s x p qs body a b} (valid : TupleShape.Valid a) :
      Path w h s (some (.arr a b)) false (.lambda (p :: qs) body) →
      DomainIn ns ps p x (TupleShape.lower a) →
      (∀ t ∈ (simple p).bind Prod.snd, Shape.TypeOf ns ps t.val a) →
      Path w h (s.push x a valid) (some b) false (curry qs body).val
  | operand {s k active e v} : Path w h s k active e → v ∈ operands e → Path w h s none active v
  | value {s k active b body x init a} (valid : TupleShape.Valid a) :
      Path w h s k active (.letIn b body) → bindingRhs b = some (x, init) →
      Shape.Grouping w ns ps s.names s.ctx s.keys init.val a →
      Path w h (s.push x.val a valid) none active body.val
  | quant {s k active u bs e t} : Path w h s k active (.quant u bs e) →
      Inputs w ns ps s bs t → Path w h t none true e.val
  | image {s k active isList e bs g t v} : Path w h s k active (.comprehension isList e bs g) →
      Inputs w ns ps s (Shape.domains ns s.names isList e bs) t →
      v ∈ [e.val, g.val] → Path w h t none true v

/-- Reuse keys only at this exact source node and complete ordered telescope. -/
structure Focus (w : World) (h : Header jobs file ns ps) (q : Site ps) where
  scope : Scope ps
  path : Path w h scope none true q.node
  names : scope.names = q.locals
  carriers : List.ofFn scope.ctx = List.ofFn q.ctx

def Focus.keys {h : Header jobs file ns ps} {q : Site ps} (f : Focus w h q) : Shape.Locals q.ctx :=
  f.scope.keys.forward (ls := f.scope.names) q.locals q.ctx

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed
