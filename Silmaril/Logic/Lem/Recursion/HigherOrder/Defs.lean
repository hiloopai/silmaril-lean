module

public import Silmaril.Logic.Lem.Recursion.Spine.Source
public import Silmaril.Logic.Lem.Development.Primitives.Defs

/-! # Recursion with a function value in scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder
open Core

section
universe u v
variable {A : Type u} {B : A → Type v}
  (Φ : ((x : A) → B x) → (x : A) → B x) (r : A → A → Prop)

/-- Test *any* two proposed recursive functions. At x the body can
observe their results only on predecessors of x. -/
def Local : Prop :=
  ∀ x f g, (∀ y, r y x → f y = g y) → Φ f x = Φ g x

/-- Supply a total function to the higher-order body. Recursive
evaluation is confined to predecessors. Locality makes all other
entries immaterial. -/
def run [DecidableRel r] (wf : WellFounded r) (pad : (x : A) → B x) : (x : A) → B x :=
  wf.fix fun x rec => Φ (fun y => if h : r y x then rec y h else pad y) x
end

variable {F : Fragment} {n : Nat} {a b : Ty n}

/-- The self variable denotes the whole function. The result may
itself be a function. No syntactic restriction on self occurrences. -/
abbrev Body (F : Fragment) (a b : Ty n) := Term F (one (.arr a b)) (.arr a b)

variable (u : Body F a b) {D : TypeModel} (M : Model F) (δ : TyEnv n)

def step : (Val δ a → Val δ b) → Val δ a → Val δ b := (Term.lam u).value M δ

/-- Orders may vary with the model and type assignment. Decidability
is needed to run the padded recursion. A mathematical order may use
classical decidability. -/
structure Descent where
  order : WellFoundedRelation (Val δ a)
  test : DecidableRel order.rel
  depends : Local (step u M δ) order.rel

def Descent.eval (h : Descent u M δ) : Val δ a → Val δ b :=
  letI := h.test
  run (step u M δ) h.order.rel h.order.wf (fun _ => (b.denote δ).point)

def table (h : ∀ η, Descent u M η) : Model (Spine.decl (.arr a b))
  | _, .fresh, η => (h η).eval

/-- Restore the canonical global at the current type assignment. -/
def sides (_ : Unit) :
    let T := Term (F.sum (Spine.decl (.arr a b))) Fin.elim0 (.arr a b)
    T × T := (Spine.self _, Spine.bindSelf u)

/-- The original unfolding equation alone. Existence and uniqueness
are separate theorems with a descent premise. -/
def solutions : Development.PrimitiveRelation F (Spine.decl (.arr a b)) :=
  fun old v =>
    letI := old.types
    ∀ η, let f := v _ .fresh η
      f = step u old.terms η f

end Silmaril.Logic.Lem.Recursion.HigherOrder
