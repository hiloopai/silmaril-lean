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

public theorem sorted12 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 384 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 384 32).trans (by replay_normalized)

public theorem order12 :
    order.checkRange Actions.Default.witness.rowCount 384 32 = true := by
  replay_normalized

public theorem sorted13 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 416 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 416 32).trans (by replay_normalized)

public theorem order13 :
    order.checkRange Actions.Default.witness.rowCount 416 32 = true := by
  replay_normalized

public theorem sorted14 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 448 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 448 32).trans (by replay_normalized)

public theorem order14 :
    order.checkRange Actions.Default.witness.rowCount 448 32 = true := by
  replay_normalized

public theorem sorted15 :
    resort.checkRange defaultGrammar (order.relabel Actions.Default.rows) defaultInput 480 32 = true :=
  (resort.checkRange_relabel defaultGrammar Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 480 32).trans (by replay_normalized)

public theorem order15 :
    order.checkRange Actions.Default.witness.rowCount 480 32 = true := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
