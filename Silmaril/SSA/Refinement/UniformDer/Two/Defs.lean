module

public import Silmaril.SSA.Refinement.UniformDer.Example.Defs

/-!
# Lose a location across a decreasing backedge

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.TwoRounds

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open ForgetLocation (K M exit loc void Label)
open Nom SepAlg
open scoped ProdAlg Pointwise

noncomputable section

abbrev fromTy := LTy.prod loc void
abbrev toTy := LTy.prod void void

/-- First jump back with unit. On the next entry take the exit. -/
def source : Label (.prod void fromTy) fromTy :=
  .pair (.lam (.app (.snd (.snd .stoup)) .unit)) (.fst .stoup)

def target : Label (.prod void toTy) toTy :=
  .pair (.snd (.snd .stoup)) (.fst .stoup)

/-- Preserve the two labels, dropping the first label's location argument. -/
def erase : Label toTy fromTy := .pair (.lam (.app (.fst .stoup) .unit)) (.snd .stoup)

abbrev src := LTyR.prod M K
abbrev dst := LTyR.prod K K
abbrev left := source.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))
abbrev right := erase.ssubst target
abbrev loopL := CTm.fix exit source
abbrev loopR := erase.ssubst (.fix exit target)

abbrev Fixed := CDerOn (specs ℕ) (eff ℕ) (ax ℕ) Rules

end

end SSA.Designated.SC.Std.TwoRounds
