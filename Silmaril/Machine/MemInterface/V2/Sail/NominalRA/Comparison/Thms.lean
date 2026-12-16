module

public import Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Thms

/-! # Equivalence of three release/acquire interpretations on ordinary bytes -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.NominalRA

open Silmaril.X86.MemoryModel.Tso
open DialectBridge (World Cell sail ssa ready unfenced)
open Silmaril.SSA.MemoryDialects (raObs)

variable {keys : Finset (Name Nat)} {s : World} {u : Mem} {es : List Cell}

private theorem no_fence (ok : ∀ e ∈ es.map sail, allows keys e) : ∀ e ∈ es, unfenced e := by
  intro e he
  have h := ok _ (List.mem_map_of_mem he)
  cases e <;> trivial

/-- Krishnaswami's nominal actions and the SSA ranked-write machine have
the same endpoints on reserved, mapped ordinary bytes. -/
theorem dialect_iff (ok : ∀ e ∈ es.map sail, allows keys e) (live : ∀ e ∈ es, ready s e) :
    (∃ w, Execution step (initial keys s.heap) (es.map sail) w ∧ observes keys s.heap w u) ↔
      (raObs s).result (es.map ssa) { s with heap := u } := by
  rw [← execution_iff ok]
  exact ⟨fun ⟨_, run, eq⟩ => eq ▸ DialectBridge.ra_result run live,
    fun h => DialectBridge.ra_recover h (no_fence ok)⟩

/-- Completion and all LambdaSSA return values are retained in the nominal interpretation. -/
theorem block_iff {T : Type} [DecidableEq T] {keys : Finset (Name T)} {m : Mem}
    {q : T → BlockBridge.Cursor} {o : BlockModels.Outcome T} (ok : ∀ e ∈ o.events, allows keys e) :
    o ∈ BlockModels.base .ra q m ↔ BlockBridge.evaluates q o.events o.values ∧
      ∃ w, Execution step (initial keys m) o.events w ∧ observes keys m w o.heap := by
  rw [BlockModels.base_iff, BlockModels.feasible, execution_iff ok]

end Silmaril.Machine.MemInterface.V2.Sail.NominalRA
