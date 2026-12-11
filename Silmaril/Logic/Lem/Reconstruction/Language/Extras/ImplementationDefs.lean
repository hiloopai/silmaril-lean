module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Thms

/-! # Local implementation checks for records and resolved binder expansions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Expression Pattern.Linker
open Sugar.Source (applyT MonadInfo)
variable {F : Fragment} {D : TypeModel} {M : Model F} {g : Store} {ns : Elaboration.Namespace}
  {ps : List String} {sizes : List (String × Nat)} {δ : TyEnv ps.length}

abbrev Children (F : Fragment) {n : Nat} (qs : Fin n → Site ps) := ∀ i, (qs i).Code F

/-- A split reuses the child. A selector implements the declared field
operation. Introductions and updates are compared through projections
at written and retained slots of a realized record. -/
def Records.Implements (v : @Inputs D _ δ) (M : Model F) {s n} {qs : Fin n → Site ps}
    (op : Records ns ps s qs) (cs : Children F qs) (t : s.Code F) : Prop :=
  match op with
  | .split _ => t = cs 0
  | .get (k := k) (a := a) (b := b) _ _ => ∃ selector : Term F _ (.arr a b),
      t = .app selector (cs 0) ∧ ∀ ρ, selector.eval M δ ρ = v.patterns.field k a b
  | .make r x _ => r.Laws v.patterns.field v.records ∧
      ∀ ρ, x.Observed (fun i => (cs i).eval M δ ρ) v.patterns.field (t.eval M δ ρ) none
  | .update r x => r.Laws v.patterns.field v.records ∧
      ∀ ρ, x.Observed (fun i => (cs i.succ).eval M δ ρ) v.patterns.field (t.eval M δ ρ)
        (some ((cs 0).eval M δ ρ))

variable [O : @Pattern.Observations D] {l : Pattern.Locals ps.length} {a b : Ty ps.length}

/-- Intermediate sets are predicates. Box only at a nominal boundary. -/
def Query.inner : Query ps → Ty ps.length
  | .test .. => .bool
  | .collect a .. => .list a
  | .image a .. => Sugar.setTy a

noncomputable def Query.read (δ : TyEnv ps.length) : (q : Query ps) → Val δ q.result → Val δ q.inner
  | .test .. | .collect .. => id
  | .image a .. => members δ a

def Query.over (d : Sugar.Domain M l.ctx a) (p : Pattern.Pat M a) :
    (q : Query ps) → q.unordered → Sugar.Expr M (p.scope l) q.inner → Sugar.Expr M l q.inner
  | .test all _, _, e => .quant all d p e
  | .collect .., h, _ => h.elim
  | .image .., _, e => .image d p e

def Query.along (xs : Term F l.ctx (.list a)) (p : Pattern.Pat M a) :
    (q : Query ps) → Sugar.Expr M (p.scope l) q.inner → Sugar.Expr M l q.inner
  | .test all _, e => .quant all (.list xs) p e
  | .collect .., e => .collect xs p e
  | .image .., e => .image (.list xs) p e

/-- Pattern projections agree individually, and names and types
extend the incoming telescope in the same order. -/
structure Bound (M : Model F) (ops : @Patterns.Ops D _ δ) {src bound}
    (s : Patterns.Binds ns ps sizes src a bound (l.map Prod.fst) g.values g.ordinary) where
  pat : Pattern.Pat M a
  implements : Patterns.Implements ops s.tree pat

theorem Bound.scope {ops : @Patterns.Ops D _ δ} {src bound}
    {s : Patterns.Binds ns ps sizes src a bound (l.map Prod.fst) g.values g.ordinary} (r : Bound M ops s) :
    bound ++ l = r.pat.scope l :=
  (s.scope l).symm.trans (r.implements.scope l)

def innerTerm (l : Pattern.Locals ps.length) (t : Term F (scope l).val a) := (scope l).property.inward t

/-- Reuse the resolved sugar operators. Restricted domains consume
one child here. Only the remaining children see the pattern locals. -/
def Ranges.Implements (ops : @Patterns.Ops D _ δ) {l seen bs q n} {qs : Fin n → Site ps}
    (s : Ranges g ns ps sizes l seen bs q qs) (cs : Children F qs) (e : Sugar.Expr M l q.inner) : Prop :=
  match s with
  | .test => e = .core (innerTerm l (cs 0))
  | .collect => e = .guard (innerTerm l (cs 1)) (.list [innerTerm l (cs 0)]) (.list [])
  | .image => ∃ Q, e = .guard (innerTerm l (cs 1)) (.set Q [innerTerm l (cs 0)]) (.set Q [])
  | .name (a := a) (x := x) h _ _ next => ∃ Q body,
      next.Implements ops cs body ∧ e = q.over (.unbounded Q) (.bind (a := a) x.val) h body
  | .list s _ next => ∃ r : Bound M ops s, ∃ body,
      next.Implements ops (fun i => cs i.succ) body ∧
      e = q.along (innerTerm l (cs 0)) r.pat (r.scope ▸ body)
  | .set h s _ next => ∃ k : Sugar.Sets.Codec M, ∃ Q, ∃ r : Bound M ops s, ∃ body,
      next.Implements ops (fun i => cs i.succ) body ∧
      e = q.over (.set Q (.app k.read (innerTerm l (cs 0)))) r.pat h (r.scope ▸ body)

/-- The symbol map determines the module bind at each instantiation.
A refutable action needs the designated value for the whole result. -/
def Lines.Implements (ops : @Patterns.Ops D _ δ) (f : Hom g.frag F) (m : MonadInfo g.frag)
    {b result l bs n} {qs : Fin n → Site ps} (s : Lines g ns ps sizes m.t b result l bs qs)
    (cs : Children F qs) (e : Sugar.Expr M l (applyT m.t b)) : Prop :=
  match s with
  | .done => e = .core (innerTerm l (cs 0))
  | .bind (a := a) s next => ∃ r : Bound M ops s, ∃ body,
      let op := (m.op a b).map f
      let act := innerTerm l (cs 0)
      next.Implements ops f m (fun i => cs i.succ) body ∧
      ((∃ h, e = .bind op act r.pat h (r.scope ▸ body)) ∨
       ∃ miss, M Sugar.arbitraryScheme miss (fun _ => (applyT m.t b).denote δ) = ((applyT m.t b).denote δ).point ∧
         e = .bindCase op act r.pat miss (r.scope ▸ body))

/-- Check the syntax of the lowering against the actual child terms.
Set codecs, pattern projections and the library carry the primitive laws. -/
def Binders.Implements (ops : @Patterns.Ops D _ δ) (f : Hom g.frag F) (L : Sugar.Library M)
    {s n} {qs : Fin n → Site ps} (op : Binders g ns ps sizes s qs) (cs : Children F qs) (t : s.Code F) : Prop :=
  match op with
  | .set => ∃ k : Sugar.Sets.Codec M, ∃ Q, t = .app k.write (L.setLiteral Q (List.ofFn cs))
  | .quant h _ q => ∃ e, q.Implements ops cs e ∧ t = h.outward (e.lower L)
  | .collect h _ q => ∃ e, q.Implements ops cs e ∧ t = h.outward (e.lower L)
  | .image h q => ∃ k : Sugar.Sets.Codec M, ∃ e,
      q.Implements ops cs e ∧ t = h.outward ((Sugar.Expr.box k e).lower L)
  | .action m h _ q => ∃ e, q.Implements ops f m cs e ∧ t = h.outward (e.lower L)

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
