module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Four.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatPage.Defs
import all Silmaril.Formats.Parquet.FlatScan.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.Footer.Defs
import all Silmaril.Formats.Parquet.Footer.Framing.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Hybrid.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.Page.Checksum.Defs
import all Silmaril.Formats.Parquet.Page.Checksum.Scan.Defs
import all Silmaril.Formats.Parquet.Page.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.Parquet.Payload.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs
import all Silmaril.Formats.Parquet.Plain.Defs
import all Silmaril.Formats.Parquet.ScalarPage.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.ThriftCompact.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Kernel-checked read of `ordered-four-v1.parquet` under the ordered relation.

The unfolding and the rewrite of the footer check's sibling-name `HashSet` to
its proven-equal list reference happen with the source abstracted. Only
`decide +kernel` sees the concrete bytes, and it runs the unmodified reader. -/

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Four

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered
open Silmaril.Formats.Parquet.WholeFile.Ordered.Four

private def readsAs (source : Silmaril.Formats.Bytes)
    (expected : List (String × Kind) × List (List (Option Cell))) : Bool :=
  match readFile {} source with
  | .ok table => decide (normalized table = expected)
  | .error _ => false

private theorem valid_of_readsAs {source : Silmaril.Formats.Bytes}
    {expected : List (String × Kind) × List (List (Option Cell))}
    (check : readsAs source expected = true) :
    ∃ table, Ordered.valid source table ∧ normalized table = expected := by
  unfold readsAs at check
  split at check
  · rename_i table read
    exact ⟨table, readFile_valid read, of_decide_eq_true check⟩
  · exact absurd check Bool.false_ne_true

private theorem readsAs_of_eq : ∀ file, file = bytes → readsAs file expected = true := by
  intro file same
  unfold readsAs readFile Ordered.openFile
  unfold Snapshot.check Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  subst same
  decide +kernel

theorem valid_expected : ∃ table, Ordered.valid bytes table ∧ normalized table = expected :=
  valid_of_readsAs (readsAs_of_eq bytes rfl)

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Four
