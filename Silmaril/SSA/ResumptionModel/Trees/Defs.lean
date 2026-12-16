module

public import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Elim.Thms
public import Silmaril.Semantics.Calco2019.Maybe.Resumption.Thms

/-!
# Neel Krishnaswami's trees as resumptions over Maybe

This is a new connection between *ssa-v2*, (M1), and the library's
coinductive resumption construction. The action arity may depend on the action.
-/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open CategoryTheory Calco2019

universe u
variable {Act : Type u} (R : Act → Type u)

/-- One action with a continuation for each possible response. -/
abbrev Node (Y : Type u) := Σ a : Act, R a → Y

def operations : Type u ⥤ Type u where
  obj := Node R
  map f := TypeCat.ofHom fun z => ⟨z.1, fun r => f (z.2 r)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable abbrev family :=
  Exception.parametrizedElgot Maybe.Types.elgot (operations R)

/-- Return, action, or divergence. -/
abbrev Layer (X Y : Type u) := (X ⊕ Node R Y) ⊕ PUnit.{u+1}

variable {R} {X Y : Type u}

noncomputable def observe (t : SSA.Tree R X) : Layer R X (SSA.Tree R X) :=
  t.elim (fun x => .inl (.inl x)) (fun a κ => .inl (.inr ⟨a, κ⟩)) (.inr .unit)

/-- Make a guarded tree loop from a coalgebra. Each recursive call is below an action. -/
noncomputable def step : Layer R X Y → SSA.Tree R (X ⊕ Y)
  | .inl (.inl x) => SSA.Tree.ret (.inl x)
  | .inl (.inr n) => SSA.Tree.node n.1 fun r => SSA.Tree.ret (.inr (n.2 r))
  | .inr _ => ⊥

noncomputable def unfold (b : Y → Layer R X Y) : Y → SSA.Tree R X :=
  SSA.Tree.dagger (step ∘ b)

variable (R X)

noncomputable def coalgebra : Endofunctor.Coalgebra ((family R).toParametrizedMonad.parameter X) :=
  ⟨SSA.Tree R X, TypeCat.ofHom observe⟩

end Silmaril.SSA.ResumptionModel
