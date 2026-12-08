module

public import Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreStoreValue.Vertex

/-! The vertex of a generated metadata table is tied to its Core occurrence, and an
evaluated specified store operand there fixes that vertex's write-side `ValueFacts`. -/

public section
namespace Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex

open Core Core.Dynamics CoreAdapter Preexec PreexecCat CoreActionMetadata

variable {a σ : Type}

/-- Prerequisite on the existing action origin: after successful generation, the
occurrence at a vertex's position has that vertex's row path, its supplied ID,
and the static classification recorded in its entry. -/
theorem occurrence_row {ρ : CoreGuard.Bindings Sym σ} {idsOf : Ids} {e : Body a} {deps : DependencyCandidates}
    {g : Generated σ} (h : generate ρ idsOf e deps = some g) (v : Vertex g.preexec) :
    ∃ act, occurrence e g v = some ((g.row v).1, act) ∧ idsOf (g.row v).1 = some (g.entry v).id ∧
      Classifies (g.entry v).id act (g.entry v) :=
  Proofs.occurrence_row h v

/-- `value` returns `n` exactly when the vertex's own Core occurrence is an admitted
scalar store whose operand Core evaluates to the specified integer `n` at any positive
depth, in the environment supplied for that occurrence's path. -/
theorem value_eq_some_iff {ρ : CoreGuard.Bindings Sym σ} {idsOf : Ids} {e : Body a}
    {deps : DependencyCandidates} {g : Generated σ} (h : generate ρ idsOf e deps = some g)
    (file : Program) (envAt : Path → Env) (v : Vertex g.preexec) (n : Int) (depth : Nat) :
    value file envAt e g v = some n ↔ ∃ act, occurrence e g v = some ((g.row v).1, act) ∧
      Classifies (g.entry v).id act (g.entry v) ∧ ∃ p, StoreOperand act p ∧
        evalUpdate ∅ (depth + 1) file p (envAt (g.row v).1) = .ok (.loaded (.specified (.integer n))) :=
  Proofs.value_eq_some_iff h file envAt v n depth

/-- An evaluated vertex is a store in the generated metadata, hence a write. -/
theorem value_form {ρ : CoreGuard.Bindings Sym σ} {idsOf : Ids} {e : Body a}
    {deps : DependencyCandidates} {g : Generated σ} (h : generate ρ idsOf e deps = some g)
    {file : Program} {envAt : Path → Env} {v : Vertex g.preexec} {n : Int}
    (hn : value file envAt e g v = some n) : ∃ o, (g.entry v).form = .store o :=
  Proofs.value_form h hn

/-- A specified scalar write fixes the write-side facts of `Snapshot.facts` at that
source: not whole- or indexed-unspecified, and every read equals it exactly when
the read's payload is that specified integer. -/
theorem facts_of_write {τ : Type} [DecidableEq τ] {n : Nat} (d : LoadedValues.Snapshot n τ) (s : Fin n)
    (k : Int) (hw : d.write s = some (.scalar (.specified k))) :
    d.facts.wholeWriteUnspecified s = false ∧ ∀ r,
      d.facts.indexedWriteUnspecified r s = false ∧
      (d.facts.readEqIndexed r s = true ↔ ∃ rd, d.read r = some rd ∧ rd.payload.scalar = .specified k) :=
  Proofs.facts_of_write d s k hw

/-- Composition: a snapshot whose write at `v` is the evaluated Core store payload
there has those facts for the Core-evaluated integer. -/
theorem facts_of_value {τ : Type} [DecidableEq τ] {g : Generated σ} {file : Program} {envAt : Path → Env}
    {e : Body a} {v : Vertex g.preexec} {k : Int} (d : LoadedValues.Snapshot (ids g.preexec).length τ)
    (hw : d.write v = write file envAt e g v) (hk : value file envAt e g v = some k) :
    d.facts.wholeWriteUnspecified v = false ∧ ∀ r,
      d.facts.indexedWriteUnspecified r v = false ∧
      (d.facts.readEqIndexed r v = true ↔ ∃ rd, d.read r = some rd ∧ rd.payload.scalar = .specified k) :=
  facts_of_write d v k (by rw [hw, write, hk]; rfl)

end Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex
