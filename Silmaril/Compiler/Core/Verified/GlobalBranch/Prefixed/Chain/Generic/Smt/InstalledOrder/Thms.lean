module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.InstalledOrder

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec WitnessSmt RankedReplay InstalledOrder
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length} {d : Layers (ids (preexec a l tid)).length}
  (g : Checked a l tid)

/-- The checked single-slot inventory supplies the entire order profile,
including the initial partition and active ordinary order, for either arm. -/
theorem Checked.installedProfile : Profile (g.metadata.fixed (valuation a)) tid :=
  InstalledProofs.profile g

variable (h : Equations (g.metadata.fixed (valuation a)) z d)
include h

/-- Source-specialized mask and metadata. The guard selects the last
prefix store (initializer if empty) and the reload selects the taken arm. -/
theorem Checked.installedSources :
    z.rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
    z.rf (g.rankVertex a.resultRank) = g.rankVertex a.armRank :=
  InstalledProofs.sources g h

/-- The same choices satisfy the local finite script. Only the checked
source's read values need to fit the supplied signed bounds. -/
theorem Checked.installedHolds (bounds : ReadBounds a l) : g.script.Holds (encode z) :=
  InstalledProofs.holds g h bounds

/-- Replay from the checked reader entry with the initialized slot.
The agreement concerns the two active reads, not all clock values. -/
theorem Checked.installedReplay (bounds : ReadBounds a l) (labels : Labels)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ w final, g.ActiveReadAgreement (encode z) z w ∧ a.Agreement tid labels w final :=
  InstalledProofs.replay g h bounds labels integerRuntime loadedRuntime

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
