module

public import Silmaril.SSA.Refinement.UniformReserve.Repeat.Thms

/-!
# Execution of the fork and join loop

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

local instance : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
local instance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

noncomputable section

/-- Assertion carried on the fresh fork and on the return token. -/
abbrev emptyFormula (x : ℕ) : (thr ℕ).Fml := (nothing (Γ := [.base .loc])).at ((), x)

/-- A single parent on the empty standard heap, without a run token. -/
def parent (tid x : ℕ) : Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml ((model ℕ).lab void) :=
  Cfg.closed tid (loopL.den () x) emp

/-- A still observer with no resources. -/
abbrev still : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml ((model ℕ).lab void) :=
  Pool.Env.still _ emp

/-- The released step and move relations, including the growing set of known names. -/
abbrev system := sys (model ℕ).Mt (thr ℕ).sem still

end

end SSA.Designated.SC.Std.UniformReserve.Repeat
