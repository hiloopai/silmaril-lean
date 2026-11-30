module
import all Silmaril.Formats.Lemon.Table.Runtime.Emitted.Replay.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Replay.Thms
import all Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Extended
import all Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Extended.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Reduction

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Extended

open Silmaril.Formats.Lemon.Table.Runtime.Emitted (Snapshot)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted (Profile)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private abbrev profile := Profile.extended

private theorem metadata : profile.normalized.checkReplayMetadata profile.grammar extendedInput = true := by
  replay_normalized

private theorem indices : profile.normalized.checkReplayIndices profile.grammar = true := by
  replay_normalized

private theorem covered : profile.normalized.logicalStateCount ≤ 64 * 14 := by
  change 879 ≤ 64 * 14
  decide

private theorem block0 : profile.normalized.checkReplayRange extendedInput (64 * 0) 64 = true := by
  replay_normalized

private theorem block1 : profile.normalized.checkReplayRange extendedInput (64 * 1) 64 = true := by
  replay_normalized

private theorem block2 : profile.normalized.checkReplayRange extendedInput (64 * 2) 64 = true := by
  replay_normalized

private theorem block3 : profile.normalized.checkReplayRange extendedInput (64 * 3) 64 = true := by
  replay_normalized

private theorem block4 : profile.normalized.checkReplayRange extendedInput (64 * 4) 64 = true := by
  replay_normalized

private theorem block5 : profile.normalized.checkReplayRange extendedInput (64 * 5) 64 = true := by
  replay_normalized

private theorem block6 : profile.normalized.checkReplayRange extendedInput (64 * 6) 64 = true := by
  replay_normalized

private theorem block7 : profile.normalized.checkReplayRange extendedInput (64 * 7) 64 = true := by
  replay_normalized

private theorem block8 : profile.normalized.checkReplayRange extendedInput (64 * 8) 64 = true := by
  replay_normalized

private theorem block9 : profile.normalized.checkReplayRange extendedInput (64 * 9) 64 = true := by
  replay_normalized

private theorem block10 : profile.normalized.checkReplayRange extendedInput (64 * 10) 64 = true := by
  replay_normalized

private theorem block11 : profile.normalized.checkReplayRange extendedInput (64 * 11) 64 = true := by
  replay_normalized

private theorem block12 : profile.normalized.checkReplayRange extendedInput (64 * 12) 64 = true := by
  replay_normalized

private theorem block13 : profile.normalized.checkReplayRange extendedInput (64 * 13) 64 = true := by
  replay_normalized

private theorem blocks : profile.normalized.checkReplayBlocks extendedInput 14 = true := by
  simp only [Snapshot.checkReplayBlocks, block0, block1, block2, block3, block4, block5, block6,
    block7, block8, block9, block10, block11, block12, block13, Bool.true_and]

public theorem queries_eq : (Profile.extended.normalized.tables.forPush Profile.extended.grammar).queries =
    extendedQueries :=
  Snapshot.replay_queries_eq metadata indices covered blocks

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Extended
