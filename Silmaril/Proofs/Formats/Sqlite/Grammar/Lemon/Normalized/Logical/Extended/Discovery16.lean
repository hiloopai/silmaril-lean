module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.DiscoveryData
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Thms
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Reduction

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended

open Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.DiscoveryData
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction
open Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

public theorem replay16 : run profile.grammar extendedWitness order original 128 cursor16 = some cursor17 := by
  replay_normalized

public theorem replay17 : run profile.grammar extendedWitness order original 128 cursor17 = some cursor18 := by
  replay_normalized

public theorem replay18 : run profile.grammar extendedWitness order original 128 cursor18 = some cursor19 := by
  replay_normalized

public theorem replay19 : run profile.grammar extendedWitness order original 128 cursor19 = some cursor20 := by
  replay_normalized

public theorem replay20 : run profile.grammar extendedWitness order original 128 cursor20 = some cursor21 := by
  replay_normalized

public theorem replay21 : run profile.grammar extendedWitness order original 128 cursor21 = some cursor22 := by
  replay_normalized

public theorem replay22 : run profile.grammar extendedWitness order original 128 cursor22 = some cursor23 := by
  replay_normalized

public theorem replay23 : run profile.grammar extendedWitness order original 128 cursor23 = some cursor24 := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
