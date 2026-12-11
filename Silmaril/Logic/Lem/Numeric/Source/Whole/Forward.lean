module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Preservation
public import Silmaril.Logic.Lem.Numeric.Shallow.Forward

/-! # Open forwarding spines of indexed definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (Namespace Frame annotate curry bindingRhs)
open Surface (ExprNode)
open Adapter (Forward ForwardForm ForwardArgs)
open Reconstruction.Expression
variable {w : Frame} {s : Signature} {ns : Namespace} {raw e : ExprNode}
  {qs : List Surface.Pattern} {p : Surface.Path} {bs : List String} {ty : Option Surface.Ty}

def parameters (b : Surface.Binding Surface.Expr) : List Surface.Pattern :=
  match b.head with | .function _ ps => ps | .value _ => []

/-- The written RHS contracts only the inner eta-spine. Header
parameters remain free in their declared order. -/
structure Prefix (u : Forward w ns e s) (qs : List Surface.Pattern) (raw : ExprNode) where
  rest : Option Surface.Ty
  spine : ForwardForm ns qs raw u.path u.binders rest
  annotation : rest = none ∨ rest = u.annotation
  domains : List s.params.Ty
  result : s.params.Ty
  count : domains.length = qs.length
  arity : qs.length ≤ u.binders.length
  arrow : domains.foldr Ty.arr result = s.scheme.body

namespace Prefix
variable {u : Forward w ns e s} (q : Prefix u qs raw) (ν : Assignment s.params.sizes.length)

def names (_ : Prefix u qs raw) := u.binders.take qs.length

theorem length : q.names.length = q.domains.length := by
  simp only [names, List.length_take, min_eq_left q.arity, q.count]

def context : Core.Ctx s.params.types.length q.names.length :=
  fun j => (q.domains.get (j.cast q.length)).erase ν

private theorem erase_arrow (ds : List s.params.Ty) (b : s.params.Ty) (m : Nat) (h : m = ds.length) :
    (ds.foldr Ty.arr b).erase ν = Core.Ty.arrows (fun j => (ds.get (j.cast h)).erase ν) (b.erase ν) := by
  subst m
  induction ds with | nil => rfl | cons a ds ih => exact congrArg (Core.Ty.arr (a.erase ν)) ih

theorem arrow_at : s.scheme.body.erase ν = Core.Ty.arrows (q.context ν) (q.result.erase ν) :=
  (congrArg (Ty.erase ν) q.arrow.symm).trans (erase_arrow ν q.domains q.result _ q.length)

def site : Site s.params.types := ⟨q.names, q.context ν, raw, q.result.erase ν⟩

/-- The leaf is available only at the exact checked forwarding spine.
All binders and all arguments were validated by `ForwardArgs`. -/
inductive Form (q : Prefix u qs raw) (ν : Assignment s.params.sizes.length) :
    Site s.params.types → {n : Nat} → (Fin n → Site s.params.types) → Type 1 where
  | applied : Form q ν (q.site ν) Fin.elim0

variable {D : Core.TypeModel} (M : @Core.Model D w.frag) (ok : Satisfies s.scheme.ranges ν) (δ : Core.TyEnv s.params.types.length)

def meaning : Handler (q.Form ν) (@Site.Value _ D δ)
  | _, _, _, .applied, _ => Core.Curried.uncurry δ _ _
    (Eq.ndrec (motive := Core.Val δ) (M _ (u.family.symbol ν ok) δ) (q.arrow_at ν))

theorem recloses :
    letI := D
    Core.Curried.curry δ _ _ (q.meaning ν M ok δ .applied (fun j => j.elim0)) =
      Eq.ndrec (motive := Core.Val δ) (M _ (u.family.symbol ν ok) δ) (q.arrow_at ν) :=
  Datatype.curry_uncurry δ _ _ _

end Prefix
end Silmaril.Logic.Lem.Numeric.Source.Whole
