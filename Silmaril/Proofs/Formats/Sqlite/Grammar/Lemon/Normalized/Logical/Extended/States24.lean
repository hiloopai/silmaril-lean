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

public theorem sorted24 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 768 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 768 32).trans (by replay_normalized)

public theorem order24 :
    order.checkRange Actions.Extended.witness.rowCount 768 32 = true := by
  replay_normalized

public theorem sorted25 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 800 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 800 32).trans (by replay_normalized)

public theorem order25 :
    order.checkRange Actions.Extended.witness.rowCount 800 32 = true := by
  replay_normalized

public theorem sorted26 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 832 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 832 32).trans (by replay_normalized)

public theorem order26 :
    order.checkRange Actions.Extended.witness.rowCount 832 32 = true := by
  replay_normalized

public theorem sorted27 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 864 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 864 32).trans (by replay_normalized)

public theorem order27 :
    order.checkRange Actions.Extended.witness.rowCount 864 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
