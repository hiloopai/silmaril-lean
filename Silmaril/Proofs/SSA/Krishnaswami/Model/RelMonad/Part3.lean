module

public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Part2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

theorem proof_relEquiv_iter {Δ A B : Type u} (g : Δ × A → Set (B ⊕ A)) :
    relEquiv.fwd (rel.iter g) = (powerset.{u}).toIndexedElgotFreyd.iter (relEquiv.fwd g) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun (p : Δ × A) => Set.ext fun b => ?_
  obtain ⟨d, a⟩ := p
  refine (reach_hat g (fun p => (powerset.{u}).hat (Δ := Δ) (A := A) (B := B) (↾g) p)
    ?_ ?_ d a b).symm
  · intro p y
    refine (mem_powerset_bind _ _ p _).trans ?_
    constructor
    · rintro ⟨v, hv, e⟩
      cases v with
      | inl y' => cases e; exact hv
      | inr a' => cases e
    · intro h
      exact ⟨_, h, rfl⟩
  · intro d x d' x'
    refine (mem_powerset_bind _ _ (d, x) _).trans ?_
    constructor
    · rintro ⟨v, hv, e⟩
      cases v with
      | inl y' => cases e
      | inr a' => cases e; exact ⟨rfl, hv⟩
    · rintro ⟨rfl, h⟩
      exact ⟨_, h, rfl⟩

end TypeModel

end SSA
