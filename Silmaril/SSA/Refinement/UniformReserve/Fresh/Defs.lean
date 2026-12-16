module

public import Silmaril.SSA.Refinement.UniformReserve.Image.Thms
public import Silmaril.SSA.Refinement.UniformReserve.Repeat.Thms

/-!
# A loop passing a joined thread ID to its next round

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.UniformReserve.Fresh

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

noncomputable section

abbrev tid : sigD16.Ty := .base (thr ℕ).tid
abbrev key : sigD16.LTy := .arr tid
abbrev M := Repeat.all tid
abbrev K := Repeat.K

/-- The argument at the backedge is the fresh child ID, even though
the join has already consumed the handle. -/
def source : Label (.prod void key) key :=
  .lam (forkThen (.app (.snd .stoup) (.var .z)))

/-- The intermediate body keeps the fork and join but repeats with unit. -/
def middle : Label (.prod void void) void :=
  .lam (forkSkip (.app (.snd .stoup) .unit))

def erase : Label void key := .lam (.app .stoup .unit)
abbrev target := repeatUnit
abbrev left := source.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))
abbrev via := erase.ssubst middle
abbrev right := erase.ssubst target
abbrev loopL := CTm.fix exit source
abbrev loopR := erase.ssubst (.fix exit target)

end

end SSA.Designated.SC.Std.UniformReserve.Fresh
