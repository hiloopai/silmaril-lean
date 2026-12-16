module

public import Silmaril.SSA.MixedSafety.World.Thms
public import Silmaril.SSA.MixedSafety.CellTest.Defs
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Thms

/-! Neel Krishnaswami's atomic stage with the ghost step, as specified
in ssa-v2, cas.md §8.2 item 9 and decision 68. The two machines use
the same observation. Only the assertion interpretation keeps cells. -/

@[expose] public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable (𝔸 F : Type) [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]

/-- States of assertions. Atomic protocol shares live in the second component. -/
abbrev State := Heap 𝔸 × Cells 𝔸 F

variable {𝔸 F}

theorem state_w1 : NomSepAlg.W1 𝔸 (State 𝔸 F) := prodAlg_W1 Heap.w1 FMap.w1

/-- Read the last value of each history and retain the logical cells. -/
noncomputable def logical (m : Atomic.CMem 𝔸 F) : State 𝔸 F := (RAV.erase m.1, m.2)

/-- The state visible to the physical pool. -/
noncomputable def physical (F : Type) [Nominal 𝔸 F] (m : Mem 𝔸) : State 𝔸 F := (RAV.erase m, emp)

theorem logical_join {p g z : Atomic.CMem 𝔸 F} (hj : Join p g z) :
    Join (logical p) (logical g) (logical z) := ⟨erase_join hj.1, hj.2⟩

theorem physical_smul (π : FinPerm 𝔸) (m : Mem 𝔸) :
    physical F (π • m) = π • physical F m :=
  Prod.ext (erase_smul π m) (NomSepAlg.smul_emp π).symm

variable (𝔸 F) {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

abbrev signature := ghostSig 𝔸 (Atomic.asig 𝔸) El (State 𝔸 F)

/-- Supplies the thread ghost step. Its ordinary operations are never selected. -/
noncomputable abbrev auxiliary := (Std.machD16 𝔸).passive (Cells 𝔸 F)

/-- Pool memory consists of RA histories alone. -/
noncomputable abbrev pool :=
  ghostMach El (Atomic.mach 𝔸) (physical F) (auxiliary 𝔸 F)

/-- Parts carry cells passively, including through every ghost step. -/
noncomputable abbrev parts :=
  ghostMach El (Atomic.machC 𝔸 F) (physical F ∘ Prod.fst) (auxiliary 𝔸 F)

noncomputable abbrev stageBeside : Beside (pool 𝔸 F El) (parts 𝔸 F El) :=
  beside El (physical F) (auxiliary 𝔸 F) state_w1 (Atomic.besideC 𝔸 F)

variable {𝔸 F} {L : Type} [Nominal 𝔸 L]
  (sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L) (app : F → Val 𝔸 → L)

/-- Retain the four released atomic protocols unchanged. -/
noncomputable abbrev atFamG := ghostFamily El (State 𝔸 F) (Atomic.Protocols.atFam sem app)

noncomputable abbrev stageWorld : WExt (stageBeside 𝔸 F El) (atFamG El sem app) :=
  world El (physical F) (auxiliary 𝔸 F) state_w1 (Atomic.Protocols.atExt sem app)

variable {X : Type} [Nominal 𝔸 X]

abbrev ASafeG : RSafeRel 𝔸 (signature 𝔸 F El) (Atomic.CMem 𝔸 F) L X :=
  RSafeX (parts 𝔸 F El) sem (atFamG El sem app)

abbrev AGoodG (Q : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X) (Z : RPostS 𝔸 (Atomic.CMem 𝔸 F) L) :=
  Good (stageBeside 𝔸 F El) sem (stageWorld El sem app) Q Z

end Silmaril.SSA.MixedSafety
