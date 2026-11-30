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

public theorem row20 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 640 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 640 32).trans (by replay_normalized)

public theorem row21 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 672 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 672 32).trans (by replay_normalized)

public theorem row22 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 704 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 704 32).trans (by replay_normalized)

public theorem row23 :
    checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 736 32 = true :=
  (checkRange_relabel extendedGrammar Actions.Extended.symbols Actions.Extended.rows order (sourceRow Actions.Extended.witness)
    (sourceRow_eq Actions.Extended.witness) extendedInput 736 32).trans (by replay_normalized)

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
