module

public import Silmaril.SSA.Refinement.UniformReserve.Fork.Thms
public import Silmaril.SSA.Refinement.UniformDer.Example.Thms

/-!
# Threaded feedback with a hidden location

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.UniformReserve.Repeat

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void loc erase exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

noncomputable section

/-- All parts, with no effect guarantees. -/
abbrev all (a : sigD16.Ty) : LTyR (thr ℕ).parts [] (.arr a) :=
  .arr a ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩ Fx.none

abbrev M := all (.base .loc)
abbrev K := all .unit

/-- The ghost location must equal the current location, independent of ownership. -/
def same : CAssn (thr ℕ) [.base .loc, .base .loc] :=
  ⟨fun γ => {_q | γ.2 = γ.1.2}, fun π _ _ h => congrArg (π • ·) h⟩

abbrev V : LTyR (thr ℕ).parts [.base .loc] loc :=
  Ref.LTyR.arr (I := (thr ℕ).parts) (.base .loc) same Fx.none

/-- Each round forks an empty child, joins it and repeats with the same location. -/
def source : Label (.prod void loc) loc := .lam (forkSkip (.app (.snd .stoup) (.var .z)))

/-- The projected loop has silent unit feedback. -/
abbrev target := repeatUnit
abbrev left := source.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))
abbrev right := erase.ssubst target
abbrev loopL := CTm.fix exit source
abbrev loopR := erase.ssubst (.fix exit target)

end

end SSA.Designated.SC.Std.UniformReserve.Repeat
