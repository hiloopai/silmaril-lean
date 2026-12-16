module

public import Silmaril.SSA.Refinement.Uniform.Loop.Defs

/-!
# Testing consecutive history entries

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

/-- Each marked, quiet transition advances the checked prefix by one. -/
abbrev observer : Pool.Env ℤ World Formula Unit where
  Q := ℕ
  part j := (reader j, emp)
  move j B N l b j' := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ b = true ∧ j' = j + 1

noncomputable abbrev start (c : Code Unit) := Pool.Cfg.one Pool.Tbl.nil (0 : ℤ) c initial none

end SSA.Refinement.Uniform
