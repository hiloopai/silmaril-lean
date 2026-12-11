module

public import Silmaril.Logic.Lem.Reconstruction.Language.Common
public import Silmaril.Logic.Lem.Reconstruction.Language.Pattern
public import Silmaril.Logic.Lem.Sugar.Adapter.Constraints
public import Silmaril.Logic.Lem.Sugar.Source.Monad
public import Silmaril.Logic.Lem.Sugar.Sets.Head
public import Silmaril.Logic.Lem.Pattern.Source.Defs

/-! # Lexical premises of quantifiers, comprehensions and do blocks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Elaboration Expression
open Pattern (Locals)
open Pattern.Linker (SameScope)
open Pattern.Source (atScope)
open Sugar.Source (MonadInfo applyT setBinders)

variable {ps : List String}

/-- The result and the final source operands remain fixed when descending
under the binders. A list comprehension can range only over lists. -/
inductive Query (ps : List String) where
  | test (all : Bool) (body : Surface.Expr)
  | collect (a : Ty ps.length) (elem pred : Surface.Expr)
  | image (a : Ty ps.length) (elem pred : Surface.Expr)

def Query.result : Query ps → Ty ps.length
  | .test .. => .bool
  | .collect a .. => .list a
  | .image a .. => Sugar.Sets.ty a

def Query.unordered : Query ps → Prop
  | .test .. | .image .. => True
  | .collect .. => False

def pairSites (l : Locals ps.length) (a : Ty ps.length) (e g : Surface.Expr) : Fin 2 → Site ps :=
  Fin.cons (atScope l e a) fun _ => atScope l g .bool

/-- Domains use the preceding scope. Names introduced by this query
must be distinct and may shadow names from the enclosing expression. -/
inductive Ranges (g : Store) (ns : Namespace) (ps : List String) (sizes : List (String × Nat)) :
    Locals ps.length → List String → List (Surface.Binder Surface.Expr) →
    Query ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | test {l seen all e} : Ranges g ns ps sizes l seen [] (.test all e) (fun _ : Fin 1 => atScope l e .bool)
  | collect {l seen a e pred} : Ranges g ns ps sizes l seen [] (.collect a e pred) (pairSites l a e pred)
  | image {l seen a e pred} : Ranges g ns ps sizes l seen [] (.image a e pred) (pairSites l a e pred)
  | name {l seen x a bs q n} {qs : Fin n → Site ps} :
      q.unordered → ns.constructorAt [x.val] = none → x.val ∉ seen →
      Ranges g ns ps sizes ((x.val, a) :: l) (x.val :: seen) bs q qs →
      Ranges g ns ps sizes l seen (.name x :: bs) q qs
  | list {l seen p a bound e bs q n} {qs : Fin n → Site ps} :
      Patterns.Binds ns ps sizes p a bound (l.map Prod.fst) g.values g.ordinary →
      (bound.map Prod.fst ++ seen).Nodup →
      Ranges g ns ps sizes (bound ++ l) (bound.map Prod.fst ++ seen) bs q qs →
      Ranges g ns ps sizes l seen (.list p e :: bs) q (Fin.cons (atScope l e (.list a)) qs)
  | set {l seen p a bound e bs q n} {qs : Fin n → Site ps} :
      q.unordered → Patterns.Binds ns ps sizes p a bound (l.map Prod.fst) g.values g.ordinary →
      (bound.map Prod.fst ++ seen).Nodup →
      Ranges g ns ps sizes (bound ++ l) (bound.map Prod.fst ++ seen) bs q qs →
      Ranges g ns ps sizes l seen (.set p e :: bs) q (Fin.cons (atScope l e (Sugar.Sets.ty a)) qs)

/-- The monad is a module, irrespective of local value shadowing. Both
schemes must occur at that module's resolved keys. -/
def Exports (g : Store) (ns : Namespace) (p : Surface.Path) (m : MonadInfo g.frag) : Prop :=
  ∃ md, ns.ContainsModule (components p) md ∧ TypeIn md ["a"] Sugar.Adapter.unaryT.val m.t ∧
    md.values.lookup "return" = some m.ret.val ∧ md.values.lookup "bind" = some m.bind.val

inductive Lines (g : Store) (ns : Namespace) (ps : List String) (sizes : List (String × Nat))
    (t : Ty 1) (b : Ty ps.length) (result : Surface.Expr) :
    Locals ps.length → List (Surface.Pattern × Surface.Expr) →
    {n : Nat} → (Fin n → Site ps) → Type 1 where
  | done {l} : Lines g ns ps sizes t b result l [] (fun _ : Fin 1 => atScope l result (applyT t b))
  | bind {l p a bound e bs n} {qs : Fin n → Site ps} :
      Patterns.Binds ns ps sizes p a bound (l.map Prod.fst) g.values g.ordinary →
      Lines g ns ps sizes t b result (bound ++ l) bs qs →
      Lines g ns ps sizes t b result l ((p, e) :: bs) (Fin.cons (atScope l e (applyT t a)) qs)

inductive Binders (g : Store) (ns : Namespace) (ps : List String) (sizes : List (String × Nat)) :
    Forms ps where
  | set {ls Γ es a} : Binders g ns ps sizes ⟨ls, Γ, .set es, Sugar.Sets.ty a⟩
      (fun i => ⟨ls, Γ, (es.get i).val, a⟩)
  | quant {ls Γ all bs e l n} {qs : Fin n → Site ps} :
      SameScope l ls Γ → bs ≠ [] → Ranges g ns ps sizes l [] bs (.test all e) qs →
      Binders g ns ps sizes ⟨ls, Γ, .quant all bs e, .bool⟩ qs
  | collect {ls Γ a e bs pred l n} {qs : Fin n → Site ps} :
      SameScope l ls Γ → bs ≠ [] → Ranges g ns ps sizes l [] bs (.collect a e pred) qs →
      Binders g ns ps sizes ⟨ls, Γ, .comprehension true e bs pred, .list a⟩ qs
  | image {ls Γ a e bs pred l n} {qs : Fin n → Site ps} :
      SameScope l ls Γ → Ranges g ns ps sizes l [] (setBinders ns ls e bs) (.image a e pred) qs →
      Binders g ns ps sizes ⟨ls, Γ, .comprehension false e bs pred, Sugar.Sets.ty a⟩ qs
  | action {ls Γ p bs e b l n} {qs : Fin n → Site ps} (m : MonadInfo g.frag) :
      SameScope l ls Γ → Exports g ns p m → Lines g ns ps sizes m.t b e l bs qs →
      Binders g ns ps sizes ⟨ls, Γ, .doBlock p bs e, applyT m.t b⟩ qs

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
