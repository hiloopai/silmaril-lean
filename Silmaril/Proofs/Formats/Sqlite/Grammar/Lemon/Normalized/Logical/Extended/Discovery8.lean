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

public theorem replay8 : run profile.grammar extendedWitness order original 128 cursor8 = some cursor9 := by
  replay_normalized

public theorem replay9 : run profile.grammar extendedWitness order original 128 cursor9 = some cursor10 := by
  replay_normalized

public theorem replay10 : run profile.grammar extendedWitness order original 128 cursor10 = some cursor11 := by
  replay_normalized

public theorem replay11 : run profile.grammar extendedWitness order original 128 cursor11 = some cursor12 := by
  replay_normalized

public theorem replay12 : run profile.grammar extendedWitness order original 128 cursor12 = some cursor13 := by
  replay_normalized

public theorem replay13 : run profile.grammar extendedWitness order original 128 cursor13 = some cursor14 := by
  replay_normalized

public theorem replay14 : run profile.grammar extendedWitness order original 128 cursor14 = some cursor15 := by
  replay_normalized

public theorem replay15 : run profile.grammar extendedWitness order original 128 cursor15 = some cursor16 := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
