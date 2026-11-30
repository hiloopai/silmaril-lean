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

public theorem sorted24 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 768 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 768 32).trans (by replay_normalized)

public theorem order24 :
    order.checkRange Actions.Default.witness.rowCount 768 32 = true := by
  replay_normalized

public theorem sorted25 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 800 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 800 32).trans (by replay_normalized)

public theorem order25 :
    order.checkRange Actions.Default.witness.rowCount 800 32 = true := by
  replay_normalized

public theorem sorted26 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 832 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 832 32).trans (by replay_normalized)

public theorem order26 :
    order.checkRange Actions.Default.witness.rowCount 832 32 = true := by
  replay_normalized

public theorem sorted27 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 864 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 864 32).trans (by replay_normalized)

public theorem order27 :
    order.checkRange Actions.Default.witness.rowCount 864 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
