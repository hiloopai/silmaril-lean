module

import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Thms
import Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Thms

open Silmaril.Formats.Parquet

#print axioms FlatProjection.Events.RowWindow.Query.Prepared.run_equivalent
#print axioms ColumnIndex.Signed.Pruning.Checked.filter_retained
