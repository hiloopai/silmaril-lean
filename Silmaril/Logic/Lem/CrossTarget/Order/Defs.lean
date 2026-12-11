module

public import Silmaril.Logic.Lem.Classes.Interpretation.Thms
public import Silmaril.Logic.Lem.TupleShape.Defs

/-! # Calling an installed Lem symbol in a different inferred order -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Order
open Core Classes

/-- Both maps run from installed indices to external indices. Check
the *class*, including its methods, even for an empty dictionary. -/
structure Alignment (q p : Qualified) where
  params : Fin q.plain.arity ≃ Fin p.plain.arity
  slots : Fin q.needs.length ≃ Fin p.needs.length
  body : q.plain.body.subst (Ty.param ∘ params) = p.plain.body
  needs : ∀ i, q.goals (Ty.param ∘ params) i = p.goals Ty.param (slots i)

def bijection? {m n} (f : Fin m → Fin n) : Option (Fin m ≃ Fin n) := do
  let g ← collect fun j => (List.finRange m).find? fun i => f i == j
  if h : (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) then
    return ⟨f, g, h.1, h.2⟩
  else none

/-- A parameter order can also be proposed explicitly for phantom
parameters. No relabeling of classes or constructor heads is allowed. -/
def check (q p : Qualified) (f : Fin q.plain.arity → Fin p.plain.arity) : Option (Alignment q p) := do
  let a ← bijection? f
  let g ← collect fun i => (List.finRange p.needs.length).find? fun j =>
    decide (q.goals (Ty.param ∘ a) i = p.goals Ty.param j)
  let b ← bijection? g
  if h : q.plain.body.subst (Ty.param ∘ a) = p.plain.body ∧
      ∀ i, q.goals (Ty.param ∘ a) i = p.goals Ty.param (b i) then
    return ⟨a, b, h.1, h.2⟩
  else none

/-- Use the existing rigid type matcher to propose a renaming. The
result is checked independently by both inverse laws and substitution. -/
def infer? (q p : Qualified) : Option (Alignment q p) := do
  let σ ← matchArgs q.plain p.plain.body
  let f ← collect fun i => match σ i with
    | .param j => some j
    | _ => none
  check q p f

/-- Carrier equality alone cannot distinguish a triple from a pair
containing a pair. Use the same renaming on the source tuple keys. -/
def grouped? (q p : Qualified) (x : TupleShape.Key q.plain.body) (y : TupleShape.Key p.plain.body) :
    Option {a : Alignment q p // x.val.subst (Ty.param ∘ a.params) = y.val} := do
  let a ← infer? q p
  if h : x.val.subst (Ty.param ∘ a.params) = y.val then return ⟨a, h⟩ else none

namespace Alignment
variable {q p : Qualified} (a : Alignment q p) {n d : Nat} (σ : Fin p.plain.arity → Ty n)

theorem result : q.plain.body.subst (σ ∘ a.params) = p.plain.body.subst σ :=
  (Ty.subst_comp q.plain.body (Ty.param ∘ a.params) σ).symm.trans (congrArg (Ty.subst σ) a.body)

theorem goal (i) : q.goals (σ ∘ a.params) i = p.goals σ (a.slots i) :=
  congrArg (fun g : Goal _ => (⟨g.cls, g.arg.subst σ⟩ : Goal n)) (a.needs i)

theorem domain (i) : q.domains (σ ∘ a.params) i = p.domains σ (a.slots i) :=
  congrArg Goal.dict (a.goal σ i)

/-- This is an equivalence even at specializations that identify two
type parameters. Slot identities were checked *before* specialization. -/
def arguments (V : Ty n → Type) :
    (∀ j, V (p.domains σ j)) ≃ (∀ i, V (q.domains (σ ∘ a.params) i)) :=
  (Equiv.piCongr a.slots fun i => Equiv.cast (congrArg V (a.domain σ i))).symm

variable {F : Fragment} {Γ : Ctx n d}

/-- A typed call with the external type and dictionary argument order. -/
def call (c : F.Const q.lower) (xs : ∀ j, Term F Γ (p.domains σ j)) :
    Term F Γ (p.plain.body.subst σ) :=
  a.result σ ▸ q.apply c (σ ∘ a.params) (a.arguments σ (Term F Γ) xs)

/-- Expose the full curried external interface without relinking the
original constant or changing any of its consumers. -/
def wrapper (c : F.Const q.lower) : Body F p.lower :=
  let ts := p.domains Ty.param
  abstractArgs ts (p.plain.body.subst_id ▸ a.call Ty.param c (Indreln.Binders.inner Fin.elim0 ts).var)

end Alignment
end Silmaril.Logic.Lem.CrossTarget.Order
