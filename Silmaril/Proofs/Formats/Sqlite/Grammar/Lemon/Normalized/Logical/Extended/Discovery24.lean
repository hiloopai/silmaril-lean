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

public theorem replay24 : run profile.grammar extendedWitness order original 128 cursor24 = some cursor25 := by
  replay_normalized

public theorem replay25 : run profile.grammar extendedWitness order original 128 cursor25 = some cursor26 := by
  replay_normalized

public theorem replay26 : run profile.grammar extendedWitness order original 128 cursor26 = some cursor27 := by
  replay_normalized

public theorem replay27 : run profile.grammar extendedWitness order original 128 cursor27 = some cursor28 := by
  replay_normalized

public theorem replay28 : run profile.grammar extendedWitness order original 128 cursor28 = some cursor29 := by
  replay_normalized

public theorem replay29 : run profile.grammar extendedWitness order original 128 cursor29 = some cursor30 := by
  replay_normalized

public theorem replay30 : run profile.grammar extendedWitness order original 128 cursor30 = some cursor31 := by
  replay_normalized

public theorem replay31 : run profile.grammar extendedWitness order original 36 cursor31 = some cursor32 := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
