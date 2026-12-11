module

public import Silmaril.Logic.Lem.CrossTarget.Order.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Order

/-! # Preservation of applications in the external dictionary order -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Order.Alignment
open Core Classes

variable {q p : Qualified} (a : Alignment q p) {n d : Nat} (σ : Fin p.plain.arity → Ty n)
variable {T : TypeModel} {F : Fragment} {Γ : Ctx n d} (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ)

/-- At the given slot the equivalence just copies the designated input. -/
theorem arguments_at (V : Ty n → Type) (xs : ∀ j, V (p.domains σ j)) (i) :
    a.arguments σ V xs i = (a.domain σ i).symm ▸ xs (a.slots i) :=
  Proofs.arguments a σ V xs i

/-- Valid in open contexts, including when the dictionaries themselves
are computed expressions. -/
theorem eval_call (c : F.Const q.lower) (xs : ∀ j, Term F Γ (p.domains σ j)) :
    (a.call σ c xs).eval M δ ρ =
      a.result σ ▸ q.invoke M δ c (σ ∘ a.params) (a.arguments σ (Val δ) fun j => (xs j).eval M δ ρ) :=
  Proofs.call a σ M δ ρ c xs

/-- All models, all external type assignments and all dictionaries.
There is no coherence assumption on two inputs of the same type. -/
theorem eval_wrapper (c : F.Const q.lower) (δ : TyEnv p.plain.arity) (ds : Env δ (p.domains Ty.param)) :
    Curried.uncurry δ (p.domains Ty.param) p.plain.body ((a.wrapper c).value M δ) ds =
      a.body ▸ q.invoke M δ c (Ty.param ∘ a.params) (a.arguments Ty.param (Val δ) ds) :=
  Proofs.wrapper a M c δ ds

/-- Any predicate on a goal and its argument is preserved in both directions. -/
theorem all_slots (V : Ty n → Type) (P : (g : Goal n) → V g.dict → Prop)
    (xs : ∀ j, V (p.domains σ j)) :
    (∀ i, P (q.goals (σ ∘ a.params) i) (a.arguments σ V xs i)) ↔
    (∀ j, P (p.goals σ j) (xs j)) :=
  Proofs.all_slots a σ V P xs

/-- The selected supplier trees must succeed in the external order exactly when they succeed internally. -/
theorem denotes (c : F.Const q.lower) (rs : List (Entry F)) (given : Values T δ)
    (v : Val δ (q.plain.body.subst (σ ∘ a.params))) :
    Denotes M rs δ given (.global ⟨q.plain, Symbol.qualified q c, σ ∘ a.params⟩) ρ v ↔
      ∃ ds : Env δ (p.domains σ), (∀ j, ∃ t : Evidence F (p.goals σ j),
          Selected rs t ∧ t.interpret M δ given = some (ds j)) ∧
        v = q.invoke M δ c (σ ∘ a.params) (a.arguments σ (Val δ) ds) :=
  Proofs.denotes a σ M δ ρ c rs given v

end Silmaril.Logic.Lem.CrossTarget.Order.Alignment
