module

public import Silmaril.SSA.MixedDerivations.Program.Defs
public import Silmaril.SSA.MixedDerivations.Effects.Thms
public import Silmaril.SSA.MixedDerivations.Allocation.Thms
public import Silmaril.SSA.MixedDerivations.Thms
public import Silmaril.SSA.MixedSafety.Heap.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Program

public section
namespace Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Guarded.Ref Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open scoped ProdAlg

local instance : SepAlg (Atomic.APart ℕ Unit threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (Atomic.APart ℕ Unit threads.Fml)).toSepAlg
local instance : SepAlg (LPart ℕ W threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ W threads.Fml)).toSepAlg

theorem compatible : Compatible threads actions app specs :=
  ⟨replies, fun _ _ _ => rfl, fun _ _ h _ => noCell_visible h, specs_fit⟩

theorem probe_family (γ : interp.env (loc :: ctx)) :
    probe.fam γ = liftHeap (Cells ℕ Unit) (Std.ptValF γ.1.1.2) :=
  Proofs.SSA.MixedDerivations.Allocation.probe_family γ

/-- This derivation uses both an atomic instruction and the guarded
observation rule, with the protocol token in the observation frame. -/
theorem derived (E : CEffAlg threads) (μ : Mode) :
    CDerOn specs E laws rules (.reg μ target program pre (grade E)) :=
  Proofs.SSA.MixedDerivations.Allocation.derived E μ

theorem admissible (d : ℕ) (v : Val ℕ) :
    Initial threads app (names d v) (view d v) (owned d v) emp (owned d v) ∧
      (project (owned d v), Obs.none) ∈ pre.sat (inputs d v) :=
  Proofs.SSA.MixedDerivations.Allocation.admissible d v

/-- No safety, derivability or precondition premise for this
initialized program. Both an atomic token and the initial heap
entry occur in its typed return assertion. -/
theorem good (d : ℕ) (v : Val ℕ) :
    Starts threads actions app replies (target.at (inputs d v)) (names d v) (view d v)
      (program.den (inputs d v)) Obs.none emp (owned d v) :=
  Proofs.SSA.MixedDerivations.Allocation.good d v

end Allocation

end Silmaril.SSA.MixedDerivations
