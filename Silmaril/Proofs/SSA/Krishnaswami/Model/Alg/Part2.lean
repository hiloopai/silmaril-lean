module

public import Silmaril.SSA.Krishnaswami.Model.Alg.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Alg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory

open TypeMonad

namespace Alg

variable {T : Monad (Type u)}

theorem proof_copair_ext {A B C : Alg T} {g g' : Hom (coprod A B) C}
    (h₁ : (inl A B).comp g = (inl A B).comp g') (h₂ : (inr A B).comp g = (inr A B).comp g') :
    g = g' := by
  apply Pres.hom_ext
  rintro (a | b)
  · exact Hom.congr_apply h₁ a
  · exact Hom.congr_apply h₂ b

end Alg

end SSA
