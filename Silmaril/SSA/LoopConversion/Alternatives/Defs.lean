module

public import Silmaril.SSA.LoopConversion.Cuts.Defs

/-!
# Choices of a loop conversion

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ghost.md` lines 249–265
and 315–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA`. The auxiliary conditions are Silmaril's.
-/

@[expose] public section
namespace SSA.LoopConversion.Labels
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {m n : S.LTy} {U : S.Ty}

/-- Save enough information to undo a conversion. From the restored
entry the conversion can reproduce the saved outcome, but may have others. -/
def ForwardBackup (E : EqSem T) (J : LTyR T.parts Γ m) (J' : LTyR T.parts Γ n)
    (h : CTm T Γ ξ n (.lab m)) : Prop :=
  ∃ (z : S.LTy) (Z : LTyR T.parts Γ z) (a : CTm T Γ ξ z (.lab m))
    (r : CTm T Γ ξ m (.lab z)) (π : CTm T Γ ξ n (.lab z)),
    CValidLab Z a J ∧ CValidLab J r Z ∧ CValidLab J' π Z ∧ π.Pure ∧
    CEqLab E J (a.ssubst r) .stoup J ∧ CEqLab E J' (a.ssubst π) h J ∧ Ordered Z π (r.ssubst h)

/-- Send the entry unchanged to either of two labels by the designated flip. -/
noncomputable def tags : CTm T Γ ξ (.prod (.arr U) (.arr U)) (.lab (.arr U)) :=
  .lam (.choice (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))

/-- Execute just the chosen label at the current entry. -/
noncomputable def choose (b c : CTm T Γ ξ n (.lab (.arr U))) : CTm T Γ ξ n (.lab (.arr U)) :=
  tags.ssubst (.pair b c)

end SSA.LoopConversion.Labels
