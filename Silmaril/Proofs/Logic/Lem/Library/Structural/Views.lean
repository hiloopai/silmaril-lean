module

public import Silmaril.Logic.Lem.Library.Structural.Defs

public section
namespace Silmaril.Logic.Lem.Library.Structural
open Core

variable {old : List TypeCtor} {D : TypeModel}

namespace Maybe.Proofs
variable (h : (group old).Realizes D) (δ : TyEnv 1)

theorem unpack_pack (x : Option (δ 0).carrier) : unpack h δ (pack h δ x) = x := by
  cases x <;> simp only [unpack, pack] <;> erw [h.test_make] <;> first | rfl | erw [h.select_make]; rfl

theorem pack_unpack (x : Value D δ) : pack h δ (unpack h δ x) = x := by
  obtain ⟨c, xs, rfl⟩ := h.exhaustive Fin.elim0 δ 0 x
  change Fin 2 at c
  rcases c with ⟨_ | _ | k, hk⟩
  · have e : h.make Fin.elim0 δ 0 (0 : Fin 2) xs = pack h δ none := by
      apply congrArg (h.make Fin.elim0 δ 0 (0 : Fin 2))
      funext j; exact (show Fin 0 from j).elim0
    erw [e, unpack_pack]
  · have e : h.make Fin.elim0 δ 0 (1 : Fin 2) xs = pack h δ (some (xs (0 : Fin 1))) := by
      apply congrArg (h.make Fin.elim0 δ 0 (1 : Fin 2))
      funext j; have : j = (0 : Fin 1) := Fin.eq_zero j; subst j; rfl
    erw [e, unpack_pack]
  · omega

end Maybe.Proofs
namespace Either.Proofs
variable (h : (group old).Realizes D) (δ : TyEnv 2)

theorem unpack_pack (x : (δ 0).carrier ⊕ (δ 1).carrier) : unpack h δ (pack h δ x) = x := by
  cases x <;> simp only [unpack, pack] <;> erw [h.test_make, h.select_make] <;> rfl

theorem pack_unpack (x : Value D δ) : pack h δ (unpack h δ x) = x := by
  obtain ⟨c, xs, rfl⟩ := h.exhaustive Fin.elim0 δ 0 x
  change Fin 2 at c
  rcases c with ⟨_ | _ | k, hk⟩
  · have e : h.make Fin.elim0 δ 0 (0 : Fin 2) xs = pack h δ (.inl (xs (0 : Fin 1))) := by
      apply congrArg (h.make Fin.elim0 δ 0 (0 : Fin 2))
      funext j; have : j = (0 : Fin 1) := Fin.eq_zero j; subst j; rfl
    erw [e, unpack_pack]
  · have e : h.make Fin.elim0 δ 0 (1 : Fin 2) xs = pack h δ (.inr (xs (0 : Fin 1))) := by
      apply congrArg (h.make Fin.elim0 δ 0 (1 : Fin 2))
      funext j; have : j = (0 : Fin 1) := Fin.eq_zero j; subst j; rfl
    erw [e, unpack_pack]
  · omega

end Either.Proofs
end Silmaril.Logic.Lem.Library.Structural
