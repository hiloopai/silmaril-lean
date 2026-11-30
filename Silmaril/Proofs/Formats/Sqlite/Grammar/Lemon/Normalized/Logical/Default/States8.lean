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

public theorem sorted8 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 256 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 256 32).trans (by replay_normalized)

public theorem order8 :
    order.checkRange Actions.Default.witness.rowCount 256 32 = true := by
  replay_normalized

public theorem sorted9 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 288 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 288 32).trans (by replay_normalized)

public theorem order9 :
    order.checkRange Actions.Default.witness.rowCount 288 32 = true := by
  replay_normalized

public theorem sorted10 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 320 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 320 32).trans (by replay_normalized)

public theorem order10 :
    order.checkRange Actions.Default.witness.rowCount 320 32 = true := by
  replay_normalized

public theorem sorted11 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 352 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 352 32).trans (by replay_normalized)

public theorem order11 :
    order.checkRange Actions.Default.witness.rowCount 352 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
