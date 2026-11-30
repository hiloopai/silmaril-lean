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

public theorem sorted4 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 128 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 128 32).trans (by replay_normalized)

public theorem order4 :
    order.checkRange Actions.Extended.witness.rowCount 128 32 = true := by
  replay_normalized

public theorem sorted5 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 160 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 160 32).trans (by replay_normalized)

public theorem order5 :
    order.checkRange Actions.Extended.witness.rowCount 160 32 = true := by
  replay_normalized

public theorem sorted6 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 192 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 192 32).trans (by replay_normalized)

public theorem order6 :
    order.checkRange Actions.Extended.witness.rowCount 192 32 = true := by
  replay_normalized

public theorem sorted7 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 224 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 224 32).trans (by replay_normalized)

public theorem order7 :
    order.checkRange Actions.Extended.witness.rowCount 224 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
