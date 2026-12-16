module

public import Silmaril.SSA.MixedDerivations.Allocation.Defs
public import Silmaril.SSA.MixedDerivations.Instruction.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Rules.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Allocation

public section
namespace Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open SSA.Guarded.Ref
open scoped ProdAlg

/-- Instantiate the isolated test by the released atomic allocation
rule. No cell needs to be in the allocating thread's initial part. -/
theorem alloc_fits : Fits threads actions app allocSpec False :=
  Proofs.SSA.MixedDerivations.Allocation.alloc_fits

theorem specs_fit : ∀ k, Fits threads actions app (specs.sp k) (specs.fresh k) :=
  Proofs.SSA.MixedDerivations.Allocation.specs_fit

end Allocation

end Silmaril.SSA.MixedDerivations
