module
import all Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs
public import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Thms
import all Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Reduction

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized

open Silmaril.Formats.Lemon.Semantics (QueryAgreement)
open Silmaril.Formats.Lemon.Semantics.Replay (Input)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem domain : extendedInput.checkDomain extendedGrammar = true := by replay_normalized
private theorem covered : extendedInput.limit ≤ 128 * 14 := by
  change 1760 ≤ 128 * 14
  decide

private theorem block0 : extendedInput.checkRange extendedGrammar (128 * 0) 128 = true := by
  replay_normalized

private theorem block1 : extendedInput.checkRange extendedGrammar (128 * 1) 128 = true := by
  replay_normalized

private theorem block2 : extendedInput.checkRange extendedGrammar (128 * 2) 128 = true := by
  replay_normalized

private theorem block3 : extendedInput.checkRange extendedGrammar (128 * 3) 128 = true := by
  replay_normalized

private theorem block4 : extendedInput.checkRange extendedGrammar (128 * 4) 128 = true := by
  replay_normalized

private theorem block5 : extendedInput.checkRange extendedGrammar (128 * 5) 128 = true := by
  replay_normalized

private theorem block6 : extendedInput.checkRange extendedGrammar (128 * 6) 128 = true := by
  replay_normalized

private theorem block7 : extendedInput.checkRange extendedGrammar (128 * 7) 128 = true := by
  replay_normalized

private theorem block8 : extendedInput.checkRange extendedGrammar (128 * 8) 128 = true := by
  replay_normalized

private theorem block9 : extendedInput.checkRange extendedGrammar (128 * 9) 128 = true := by
  replay_normalized

private theorem block10 : extendedInput.checkRange extendedGrammar (128 * 10) 128 = true := by
  replay_normalized

private theorem block11 : extendedInput.checkRange extendedGrammar (128 * 11) 128 = true := by
  replay_normalized

private theorem block12 : extendedInput.checkRange extendedGrammar (128 * 12) 128 = true := by
  replay_normalized

private theorem block13 : extendedInput.checkRange extendedGrammar (128 * 13) 128 = true := by
  replay_normalized

private theorem blocks : extendedInput.checkBlocks extendedGrammar 14 = true := by
  simp only [Input.checkBlocks, block0, block1, block2, block3, block4, block5, block6,
    block7, block8, block9, block10, block11, block12, block13, Bool.true_and]

public theorem extended_checked : extendedPolicy.check = true :=
  Input.policy_checked covered blocks

public theorem extended_agreement : QueryAgreement extendedQueries extendedPolicy :=
  Input.queries_agree domain covered blocks

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized
