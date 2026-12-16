module

public import Silmaril.SSA.Refinement.UniformDer.Variant.Thms

/-!
# Incorporating the exit into a round

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

-- Move the common exit inside the body so that we compare full feedback terms.
/-- Route the exit through s and pass backedges unchanged. -/
def afterExit (s : CTm T Γ ξ l (.lab k)) (m : S.LTy) :
    CTm T Γ ξ (.prod l m) (.lab (.prod k m)) :=
  .pair (.slet (.fst .stoup) s) (.snd .stoup)

/-- One source round including the final exit continuation. -/
def withExit (s : CTm T Γ ξ l (.lab k)) (t : CTm T Γ ξ (.prod k m) (.lab m)) :
    CTm T Γ ξ (.prod l m) (.lab m) := .slet (afterExit s m) t

end SSA.Designated.Ref.UniformDer
