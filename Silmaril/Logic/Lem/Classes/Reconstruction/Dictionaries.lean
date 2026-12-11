module

public import Silmaril.Logic.Lem.Classes.Interpretation.Thms

/-! # Open dictionary arguments for a specialized source symbol -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction
open Core Indreln.Binders

variable {F G : Fragment} {s : Scheme} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
    {b : Bindings Γ} {u : Symbol F s} {σ : Fin s.arity → Ty n}

/-- A forest in the order of the original constraints. Abstract leaves
must have slots in the local context. Selection is a separate judgment
because source tuple keys can affect the choice of factory. -/
structure Arguments (b : Bindings Γ) (u : Symbol F s) (σ : Fin s.arity → Ty n) where
  tree : ∀ i, Evidence F (u.signature.goals σ i)
  bound : ∀ i p, p ∈ (tree i).requirements → (b p).isSome

namespace Arguments

variable (ds : Arguments b u σ)

def rename (r : Ren Γ Δ) : Arguments (b.rename r) u σ :=
  ⟨ds.tree, fun i p h => Option.isSome_map.trans (ds.bound i p h)⟩

def push (a : Ty n) : Arguments (b.push a) u σ :=
  ⟨ds.tree, fun i p h => Option.isSome_map.trans (ds.bound i p h)⟩

def term (i : Fin u.needs.length) : Term F Γ (u.signature.domains σ i) :=
  ((ds.tree i).build b.env).get ((Evidence.build_isSome _ _).mpr fun p h =>
    Option.isSome_map.trans (ds.bound i p h))

theorem builds (i : Fin u.needs.length) : Builds b.env (ds.tree i) (ds.term i) :=
  Evidence.build_iff.mp (Option.some_get _).symm

def code (ops : Hom Data.fragment F) : Term F Γ (s.body.subst σ) :=
  u.lower ops σ ds.term

variable {T : TypeModel} (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ)

theorem interpret_term (i : Fin u.needs.length) :
    (ds.tree i).interpret M δ (b.values ρ) = some ((ds.term i).eval M δ ρ) := by
  rw [← b.eval_env (M := M)]
  exact (ds.builds i).interpret ρ

/-- Read the evidence in the model, independently of the emitted term.
Coverage of the leaves guarantees a value at every assignment. -/
def values : Env δ (u.signature.domains σ) := fun i =>
  ((ds.tree i).interpret M δ (b.values ρ)).get (congrArg Option.isSome (ds.interpret_term M δ ρ i))

def meaning : Val δ (s.body.subst σ) := u.meaning M δ σ (ds.values M δ ρ)

theorem interpret_values (i : Fin u.needs.length) :
    (ds.tree i).interpret M δ (b.values ρ) = some (ds.values M δ ρ i) :=
  (Option.some_get _).symm

end Arguments
end Silmaril.Logic.Lem.Classes.Reconstruction
