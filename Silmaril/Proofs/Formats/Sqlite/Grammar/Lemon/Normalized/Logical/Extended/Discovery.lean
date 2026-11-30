module
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Discovery0
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Discovery8
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Discovery16
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Discovery24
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

public theorem discovery_exact : Exact profile.grammar extendedWitness order original := by
  refine .trans (.segment replay0) ?_
  refine .trans (.segment replay1) ?_
  refine .trans (.segment replay2) ?_
  refine .trans (.segment replay3) ?_
  refine .trans (.segment replay4) ?_
  refine .trans (.segment replay5) ?_
  refine .trans (.segment replay6) ?_
  refine .trans (.segment replay7) ?_
  refine .trans (.segment replay8) ?_
  refine .trans (.segment replay9) ?_
  refine .trans (.segment replay10) ?_
  refine .trans (.segment replay11) ?_
  refine .trans (.segment replay12) ?_
  refine .trans (.segment replay13) ?_
  refine .trans (.segment replay14) ?_
  refine .trans (.segment replay15) ?_
  refine .trans (.segment replay16) ?_
  refine .trans (.segment replay17) ?_
  refine .trans (.segment replay18) ?_
  refine .trans (.segment replay19) ?_
  refine .trans (.segment replay20) ?_
  refine .trans (.segment replay21) ?_
  refine .trans (.segment replay22) ?_
  refine .trans (.segment replay23) ?_
  refine .trans (.segment replay24) ?_
  refine .trans (.segment replay25) ?_
  refine .trans (.segment replay26) ?_
  refine .trans (.segment replay27) ?_
  refine .trans (.segment replay28) ?_
  refine .trans (.segment replay29) ?_
  refine .trans (.segment replay30) ?_
  refine .segment replay31

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
