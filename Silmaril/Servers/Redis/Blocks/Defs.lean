module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis
open scoped List

/-- A fixed sequence of identified commands intended to execute as a single macro. -/
abbrev Block := List (Nat × Command)

/-- A command interleaving keeps each block's internal order. Occurrence IDs are global. -/
def CommandInterleaving (blocks : List Block) (order : Block) : Prop :=
  (blocks.flatten.map Prod.fst).Nodup ∧ order.Perm blocks.flatten ∧
    ∀ block ∈ blocks, block <+ order

/-- Run entire blocks in the supplied order, concatenating their ID/command/reply logs. -/
def runBlocks : Store → List Block → Observation
  | store, [] => ([], store)
  | store, block :: rest =>
    let first := run store block
    let tail := runBlocks first.2 rest
    (first.1 ++ tail.1, tail.2)

/-- Interleave at individual atomic commands, with no contiguity requirement for a block. -/
def interleaved : Outcomes (List Block) Observation :=
  fun store blocks outcome => ∃ order, CommandInterleaving blocks order ∧ run store order = outcome

/-- Each supplied block runs contiguously, with arbitrary order between whole blocks.
This is a scheduling abstraction over the core commands. -/
def blockAtomic : Outcomes (List Block) Observation :=
  fun store blocks outcome => (blocks.flatten.map Prod.fst).Nodup ∧
    ∃ order, order.Perm blocks ∧ runBlocks store order = outcome

end Silmaril.Servers.Redis

end
