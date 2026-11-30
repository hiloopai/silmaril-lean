module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Thms
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default.Certificate
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default.Discovery
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Certificate
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Discovery

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical

open Silmaril.Formats.Lemon.Table.Runtime.Normalization
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

/-- Normalize the same ordered survivors certified by `Pinned.Actions.default_actions`. -/
public theorem default_image : Image defaultGrammar Actions.Default.symbols
    (Default.order.relabel Actions.Default.rows) defaultInput :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default.image

/-- Normalize the same ordered survivors certified by `Pinned.Actions.extended_actions`. -/
public theorem extended_image : Image extendedGrammar Actions.Extended.symbols
    (Extended.order.relabel Actions.Extended.rows) extendedInput :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.image

public theorem default_numbering : Default.order.Exact Actions.Default.rows.size :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default.numbering

public theorem extended_numbering : Extended.order.Exact Actions.Extended.rows.size :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.numbering

public theorem default_symbols_eq : Actions.Default.symbols = Default.profile.normalized.symbols.toList :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default.symbols_eq

public theorem extended_symbols_eq : Actions.Extended.symbols = Extended.profile.normalized.symbols.toList :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.symbols_eq

public theorem default_discovery :
    Discovery.Exact defaultGrammar Construction.defaultWitness Default.order Default.original :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default.discovery_exact

public theorem extended_discovery :
    Discovery.Exact extendedGrammar Construction.extendedWitness Extended.order Extended.original :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.discovery_exact

/-- The emitted state ordering and tail elision for the complete default profile. -/
public theorem default_resort : Resort.Exact Default.resort defaultGrammar
    (Default.order.relabel Actions.Default.rows) defaultInput :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Default.ranking

/-- The emitted state ordering and tail elision for the complete extended profile. -/
public theorem extended_resort : Resort.Exact Extended.resort extendedGrammar
    (Extended.order.relabel Actions.Extended.rows) extendedInput :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.ranking

/-- The default C state's index-to-logical-ID array is the exact prefix
produced by the checked rank order and the tail-elision loop. -/
public theorem default_retained :
    Profile.default.source.states.toList =
      Default.resort.sorted.toRuntime.toList.take
        (Resort.cutoff (Default.resort.auto defaultGrammar (Default.order.relabel Actions.Default.rows))
          (Default.order.relabel Actions.Default.rows).size) :=
  default_resort.retained_eq

/-- The extended C state's index-to-logical-ID array is the exact prefix
produced by the checked rank order and the tail-elision loop. -/
public theorem extended_retained :
    Profile.extended.source.states.toList =
      Extended.resort.sorted.toRuntime.toList.take
        (Resort.cutoff (Extended.resort.auto extendedGrammar (Extended.order.relabel Actions.Extended.rows))
          (Extended.order.relabel Actions.Extended.rows).size) :=
  extended_resort.retained_eq

end Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical
