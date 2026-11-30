module
import all Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
public import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Rows
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Reduction

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default

open Silmaril.Formats.Lemon.Table.Runtime.Normalization
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
open Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

public theorem sorted0 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 0 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 0 32).trans (by replay_normalized)

public theorem order0 :
    order.checkRange Actions.Default.witness.rowCount 0 32 = true := by
  replay_normalized

public theorem sorted1 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 32 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 32 32).trans (by replay_normalized)

public theorem order1 :
    order.checkRange Actions.Default.witness.rowCount 32 32 = true := by
  replay_normalized

public theorem sorted2 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 64 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 64 32).trans (by replay_normalized)

public theorem order2 :
    order.checkRange Actions.Default.witness.rowCount 64 32 = true := by
  replay_normalized

public theorem sorted3 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 96 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 96 32).trans (by replay_normalized)

public theorem order3 :
    order.checkRange Actions.Default.witness.rowCount 96 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
