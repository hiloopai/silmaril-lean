module

public import Silmaril.Servers.Redis.Blocks.Defs
import Silmaril.Proofs.Servers.Redis.Blocks

public section

namespace Silmaril.Servers.Redis

/-- Composing sequential blocks threads the store and preserves the flattened log. -/
theorem runBlocks_eq_run (store : Store) (blocks : List Block) :
    runBlocks store blocks = run store blocks.flatten :=
  Proofs.Servers.Redis.runBlocks_eq_run store blocks

theorem blockAtomic_le_interleaved : blockAtomic ≤ interleaved :=
  Proofs.Servers.Redis.blockAtomic_le_interleaved

/-- From an empty store, a GET can observe the first of two SETs to the same key when
it runs between them. Both orders of the two whole blocks give a different GET reply. -/
theorem interleaved_not_blockAtomic :
    ∃ blocks outcome, interleaved Store.empty blocks outcome ∧
      ¬ blockAtomic Store.empty blocks outcome :=
  Proofs.Servers.Redis.interleaved_not_blockAtomic

end Silmaril.Servers.Redis
