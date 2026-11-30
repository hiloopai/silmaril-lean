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

public theorem sorted4 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 128 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 128 32).trans (by replay_normalized)

public theorem order4 :
    order.checkRange Actions.Default.witness.rowCount 128 32 = true := by
  replay_normalized

public theorem sorted5 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 160 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 160 32).trans (by replay_normalized)

public theorem order5 :
    order.checkRange Actions.Default.witness.rowCount 160 32 = true := by
  replay_normalized

public theorem sorted6 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 192 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 192 32).trans (by replay_normalized)

public theorem order6 :
    order.checkRange Actions.Default.witness.rowCount 192 32 = true := by
  replay_normalized

public theorem sorted7 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 224 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 224 32).trans (by replay_normalized)

public theorem order7 :
    order.checkRange Actions.Default.witness.rowCount 224 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
