module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Defs
public import Silmaril.SSA.Krishnaswami.Model.Heap.Thms

/-!
# A mixed lock invariant over the standard heap

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

/-- Custom formula language. The two name-free tags mean emp. The third tag names the inner lock. -/
abbrev Formula := Option (Option ℕ)

/-- The designated standard SC heap. Thread formulas are chosen separately. -/
abbrev World := Heap ℕ

/-- Physical resource, without the obligation token. -/
abbrev Resource := Part ℕ World Formula

/-- The existing nominal separation algebra on physical parts, specialized to this model. -/
scoped instance resourceAlgebra : SepAlg Resource := NomSepAlg.toSepAlg ℕ

/-- The level-zero emp formula. -/
abbrev lo : Formula := none

/-- The level-one emp formula. -/
abbrev hi : Formula := some none

/-- Level-one formula of the outer lock. Its only name is the inner key. -/
abbrev gate (i : ℕ) : Formula := some (some i)

/-- Low (false) gives an unheld half. High (true) gives an unheld whole. -/
abbrev inner (b : Bool) : LCell Formula := if b then LCell.full false hi else halfCell false lo

/-- The entire invariant payload, with no additional heap or tokens. -/
abbrev parcel (i : ℕ) (b : Bool) : Resource := cell World i (inner b)

/-- Exactly two possible resources at the outer formula. All other formulas protect emp. -/
def sem : Formula → Set Resource
  | some (some i) => {p | ∃ b, p = parcel i b}
  | _ => {emp}

/-- Levels satisfy low < outer = high. -/
def lvl : Formula → ℕ
  | none => 0
  | some _ => 1

end
end SSA.Pool.AcquireChoice
