module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.MixedQuery.Defs
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.MixedQuery.Correctness

public section

namespace Silmaril.Formats.Hive.Manifest.MixedQuery

open Silmaril.Relational
open TypedPartitions (Convert)

variable {Failure : Type} {profile : Profile} {partition : PartitionPredicate profile}
variable {lookup : String → Except Failure Bytes}

/-- The plan has exactly the admitted literal occurrences and preserves listing errors. -/
theorem prepare_files {AdmissionFailure : Type} (decision : PartitionPredicate profile)
    (limits : Inventory.Limits) (options : PartitionPath.Options)
    (convert : Convert Cell AdmissionFailure) (listing : List String) :
    (prepare profile partition decision lookup limits options convert listing).map Checked.files =
      prepareOrderedInventory profile.physical profile.partitions limits options convert listing :=
  Proofs.Formats.Hive.Manifest.MixedQuery.prepare_files decision limits options convert listing

/-- Skipped files have checked empty EOF under this partition predicate.
Skipped groups have the immutable mixed decoder certificate. Remaining
occurrences preserve the unpruned ordered rows and first terminal outcome. -/
theorem Checked.run_equivalent (checked : Checked profile partition lookup)
    (projection : Scan.Projection profile.output) :
    Arrow.Events.EventStream.Equivalent
      (.ok ⟨projection.schema, checked.run projection⟩)
      (.ok ⟨projection.schema, reference profile partition lookup checked.files projection⟩) :=
  Proofs.Formats.Hive.Manifest.MixedQuery.run_equivalent checked projection

end Silmaril.Formats.Hive.Manifest.MixedQuery
