module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Bindings

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
open Elaboration (Namespace Frame World Key Scope bindingRhs)
open Meaning (DomainForms Meanings values)
variable {T : Core.TypeModel} {w v : Frame} {ns : Namespace} {sig : Signature}
  {initial : Locals sig} {raw e : Surface.ExprNode} {X : DomainForms sig}
  {t : Expr w.frag sig.scheme.ranges (ctx initial) sig.scheme.body}

theorem read (hd : w.types = Vector.types T) (inh : Populated sig)
    (μ : ∀ ν ok, Meanings (Vector.types T) (X ν ok)) {u : OpenTerm w.frag sig}
    (h : Header ns raw u.locals u.type initial e sig.scheme.body) (close : h.Agrees (u := u) t)
    (body : ∀ ν ok, Meaning.Reads w.lookup ns (w.runtimeAt hd) ok
      (values (ns := ns) hd ok (μ ν ok)) u.locals raw u.term) :
    ∃ (a : Operand ns sig initial raw e) (ys : Trees w ns raw (a.family w inh X)),
      ∀ ν ok δ ρ, a.value hd w.runtime μ ys ν ok δ ρ = t.eval (w.runtimeAt hd) ν ok δ ρ := by
  let _ := Vector.types T
  refine ⟨⟨u.locals, u.type, h⟩, fun i => (body i.val i.property).choose, ?_⟩
  intro ν ok δ ρ
  exact (congrArg (fun f => h.close ν ok δ f ρ) (funext ((body ν ok).choose_spec δ))).trans
    (close T _ ν ok δ ρ)

variable {b : Surface.Binding Surface.Expr} {x : Surface.Name} {rhs : Surface.Expr} {s : Scope}

variable {z : World} {i : Adapter.Constrained.Site z}

theorem plain (eq : bindingRhs b = some (x, rhs)) (defn : Adapter.Defines T w s x.val rhs v) :
    ∃ (g : Binding T s x.val b rhs v w) (ys : g.Forest), g.Matches ys := by
  obtain ⟨a⟩ := Meaning.Varying.plain eq defn
  exact ⟨a.binding, a.trees, a.reference⟩

theorem qualified (eq : bindingRhs b = some (x, rhs)) (defn : Adapter.Constrained.Defines T i s x.val rhs v) :
    ∃ (g : Binding T s x.val b rhs v z.frame) (ys : g.Forest), g.Matches ys := by
  obtain ⟨a⟩ := Meaning.Varying.qualified eq defn
  exact ⟨a.binding, a.trees, a.reference⟩

end Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
