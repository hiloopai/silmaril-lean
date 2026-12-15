module

public import Silmaril.SSA.Krishnaswami.Model.Alg.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.Alg.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Alg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory

open TypeMonad

namespace Alg

variable {T : Monad (Type u)}

theorem copair_ext {A B C : Alg T} {g g' : Hom (coprod A B) C}
    (h₁ : (inl A B).comp g = (inl A B).comp g') (h₂ : (inr A B).comp g = (inr A B).comp g') :
    g = g' :=
  proof_copair_ext h₁ h₂

end Alg

end SSA
