module
import all Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
public import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Rows
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Reduction

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended

open Silmaril.Formats.Lemon.Table.Runtime.Normalization
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
open Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

public theorem sorted0 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 0 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 0 32).trans (by replay_normalized)

public theorem order0 :
    order.checkRange Actions.Extended.witness.rowCount 0 32 = true := by
  replay_normalized

public theorem sorted1 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 32 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 32 32).trans (by replay_normalized)

public theorem order1 :
    order.checkRange Actions.Extended.witness.rowCount 32 32 = true := by
  replay_normalized

public theorem sorted2 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 64 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 64 32).trans (by replay_normalized)

public theorem order2 :
    order.checkRange Actions.Extended.witness.rowCount 64 32 = true := by
  replay_normalized

public theorem sorted3 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 96 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 96 32).trans (by replay_normalized)

public theorem order3 :
    order.checkRange Actions.Extended.witness.rowCount 96 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
