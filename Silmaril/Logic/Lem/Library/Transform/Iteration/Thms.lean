module

public import Silmaril.Logic.Lem.Library.Transform.Iteration.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Equations
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
import all Silmaril.Logic.Lem.Library.Transform.Iteration.Defs

/-! # Forwarding, termination and the Isabelle printer for Transform.Set.lfp -/

public section
namespace Silmaril.Logic.Lem.Library.Transform.Iteration
open Core Shallow Recursion.Iteration
set_option maxRecDepth 60000
noncomputable section
variable (isa : Bool)
variable (δ : TyEnv 1) (d : Bool) (x : Sets.Carrier isa δ) (f : Sets.Carrier isa δ → Sets.Carrier isa δ)

theorem swapped : (aliasRef isa).apply δ d x f = (original isa).apply δ d f x := by
  cases isa <;> lem_rfl

theorem imported : (original isa).apply δ d f x = (Sets.value isa .unbounded).apply δ d f x := by
  cases isa <;> lem_rfl

attribute [local irreducible] Sets.project aliasRef original Sets.value

private theorem exchange : (aliasRef isa).apply δ = fun dm s g => (original isa).apply δ dm g s := by
  funext dm s g
  exact swapped isa δ dm s g

section
attribute [local irreducible] linked

/-- Agreement in both induced models, for every common type substitution. -/
theorem targets {n : Nat} (τ : Fin 1 → Ty n) (V : HOL4.FromLem.Family.Vocabulary n) :
    HOL4.FromLem.Family.family.holds (model isa) (HOL4.FromLem.Basic.comparison V (legacy isa τ) (reordered isa τ)) ∧
    ToIsabelle.family.holds (model isa) (ToIsabelle.comparison (legacy isa τ) (reordered isa τ)) := by
  refine ⟨(HOL4.FromLem.Basic.comparison_iff ..).mpr ?_, (ToIsabelle.comparison_iff ..).mpr ?_⟩
  all_goals intro ρ _
  all_goals exact exchange isa (fun i => @Ty.denote _ (linked isa).prepared.types ρ (τ i))
end

variable {isa δ d x f}

theorem trace {y : Sets.Carrier isa δ} (h : (Sets.loop isa δ d f).Trace x y) :
    (aliasRef isa).apply δ d x f = y :=
  (swapped isa δ d x f).trans ((imported isa δ d x f).trans (Sets.unbounded_trace h))

/-- The generated Isabelle client returns its seed. This is the exact
agreement condition on inputs with a finite source trace. -/
theorem returns_seed_iff (h : (Sets.loop isa δ d f).Domain x) :
    (aliasRef isa).apply δ d x f = x ↔ (Sets.loop isa δ d f).stop x = true := by
  rw [swapped, imported]
  exact Sets.returns_seed_iff h

theorem outside (h : ¬(Sets.loop isa δ d f).Domain x) :
    (aliasRef isa).apply δ d x f = Sets.fallback isa δ :=
  (swapped isa δ d x f).trans ((imported isa δ d x f).trans (Sets.unbounded_outside h))

end
end Silmaril.Logic.Lem.Library.Transform.Iteration
