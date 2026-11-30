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

public theorem row20 :
    checkRange defaultGrammar Actions.Default.symbols (order.relabel Actions.Default.rows) defaultInput 640 32 = true :=
  (checkRange_relabel defaultGrammar Actions.Default.symbols Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 640 32).trans (by replay_normalized)

public theorem row21 :
    checkRange defaultGrammar Actions.Default.symbols (order.relabel Actions.Default.rows) defaultInput 672 32 = true :=
  (checkRange_relabel defaultGrammar Actions.Default.symbols Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 672 32).trans (by replay_normalized)

public theorem row22 :
    checkRange defaultGrammar Actions.Default.symbols (order.relabel Actions.Default.rows) defaultInput 704 32 = true :=
  (checkRange_relabel defaultGrammar Actions.Default.symbols Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 704 32).trans (by replay_normalized)

public theorem row23 :
    checkRange defaultGrammar Actions.Default.symbols (order.relabel Actions.Default.rows) defaultInput 736 32 = true :=
  (checkRange_relabel defaultGrammar Actions.Default.symbols Actions.Default.rows order (sourceRow Actions.Default.witness)
    (sourceRow_eq Actions.Default.witness) defaultInput 736 32).trans (by replay_normalized)

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
