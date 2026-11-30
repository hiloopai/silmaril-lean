module
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned.Defs

namespace Silmaril.Proofs.Formats.Sqlite.Sql.Transactions.Lemon

open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon
open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned (afterPrefix frontier prefixCell table)

private abbrev checkNode := Certificate.checkNode table frontier

private theorem initialCheck : checkNode Certificate.initial = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem emptyPrefix : (afterPrefix []).all checkNode = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem ecmdPrefix : (afterPrefix (prefixCell "ecmd")).all checkNode = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem cmdlistPrefix : (afterPrefix (prefixCell "cmdlist")).all checkNode = true := by
  decide +kernel

public theorem pinned_check : Certificate.check table frontier = true := by
  have initialMem : decide (Certificate.initial ∈ frontier) = true := by decide
  simp only [Certificate.check, initialMem]
  change (true && frontier.all checkNode) = true
  rw [Bool.true_and, Pinned.frontier, List.all_cons, List.all_append, List.all_append,
    initialCheck, emptyPrefix, ecmdPrefix, cmdlistPrefix]
  rfl

end Silmaril.Proofs.Formats.Sqlite.Sql.Transactions.Lemon
