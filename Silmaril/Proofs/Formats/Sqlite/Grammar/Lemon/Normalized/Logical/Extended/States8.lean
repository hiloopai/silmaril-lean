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

public theorem sorted8 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 256 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 256 32).trans (by replay_normalized)

public theorem order8 :
    order.checkRange Actions.Extended.witness.rowCount 256 32 = true := by
  replay_normalized

public theorem sorted9 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 288 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 288 32).trans (by replay_normalized)

public theorem order9 :
    order.checkRange Actions.Extended.witness.rowCount 288 32 = true := by
  replay_normalized

public theorem sorted10 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 320 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 320 32).trans (by replay_normalized)

public theorem order10 :
    order.checkRange Actions.Extended.witness.rowCount 320 32 = true := by
  replay_normalized

public theorem sorted11 :
    resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 352 32 = true :=
  (resort.checkRange_relabel extendedGrammar Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 352 32).trans (by replay_normalized)

public theorem order11 :
    order.checkRange Actions.Extended.witness.rowCount 352 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
