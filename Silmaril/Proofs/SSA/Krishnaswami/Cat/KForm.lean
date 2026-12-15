module

public import Silmaril.SSA.Krishnaswami.Cat.KForm.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/KForm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Model

variable {M : Model V} {A B C : V} {X Y Z : M.Obj}

theorem proof_toK₀_injective (cY : Copow M M.I B Y) {Γ : V} {f f' : Γ ⟶ M.hom M.I Y}
    (h : toK₀ cY f = toK₀ cY f') : f = f' := by
  have e : ∀ k : Γ ⟶ M.hom M.I Y, M.comp (toK₀ cY k) (cY.phiInv Γ) = k := by
    intro k
    rw [toK₀, M.assoc, cY.phi_phiInv, M.comp_id]
  rw [← e f, h, e]

end Model

end SSA
