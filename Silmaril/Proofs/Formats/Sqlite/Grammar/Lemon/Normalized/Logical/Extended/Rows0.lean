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

public theorem row0 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 0 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 0 32).trans (by replay_normalized)

public theorem row1 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 32 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 32 32).trans (by replay_normalized)

public theorem row2 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 64 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 64 32).trans (by replay_normalized)

public theorem row3 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 96 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 96 32).trans (by replay_normalized)

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
