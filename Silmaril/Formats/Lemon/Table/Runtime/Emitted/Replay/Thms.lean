module
public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Replay.Defs
import Silmaril.Proofs.Formats.Lemon.Table.Runtime.Emitted.Replay

namespace Silmaril.Formats.Lemon.Table.Runtime.Emitted

open Silmaril.Formats.Lemon.Semantics.Replay (Input)

/-- A complete sparse replay identifies the two total push-query interfaces.
Missing states, symbol codes and direct cells use their ordinary lookup behavior. -/
public theorem Snapshot.replay_queries_eq {snapshot : Snapshot} {grammar : Grammar} {data : Input}
    {count : Nat} (metadata : snapshot.checkReplayMetadata grammar data = true)
    (indices : snapshot.checkReplayIndices grammar = true)
    (covered : snapshot.logicalStateCount ≤ 64 * count)
    (blocks : snapshot.checkReplayBlocks data count = true) :
    (snapshot.tables.forPush grammar).queries = data.queries grammar :=
  Proofs.Formats.Lemon.Table.Runtime.Emitted.Replay.queries_eq metadata indices
    (Proofs.Formats.Lemon.Table.Runtime.Emitted.Replay.check_rows_of_blocks covered blocks)

end Silmaril.Formats.Lemon.Table.Runtime.Emitted
