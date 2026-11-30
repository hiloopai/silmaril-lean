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

public theorem replay0 : run profile.grammar extendedWitness order original 128 cursor0 = some cursor1 := by
  replay_normalized

public theorem replay1 : run profile.grammar extendedWitness order original 128 cursor1 = some cursor2 := by
  replay_normalized

public theorem replay2 : run profile.grammar extendedWitness order original 128 cursor2 = some cursor3 := by
  replay_normalized

public theorem replay3 : run profile.grammar extendedWitness order original 128 cursor3 = some cursor4 := by
  replay_normalized

public theorem replay4 : run profile.grammar extendedWitness order original 128 cursor4 = some cursor5 := by
  replay_normalized

public theorem replay5 : run profile.grammar extendedWitness order original 128 cursor5 = some cursor6 := by
  replay_normalized

public theorem replay6 : run profile.grammar extendedWitness order original 128 cursor6 = some cursor7 := by
  replay_normalized

public theorem replay7 : run profile.grammar extendedWitness order original 128 cursor7 = some cursor8 := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
