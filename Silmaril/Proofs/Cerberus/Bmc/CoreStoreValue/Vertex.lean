module

public import Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Defs
public import Silmaril.Cerberus.Bmc.CoreStoreValue.Thms
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Proofs

open Core Core.Dynamics CoreAdapter Preexec PreexecCat CoreActionMetadata

variable {a σ : Type}

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ (i : Nat) (y : β), ys[i]? = some y →
      ∃ x, xs[i]? = some x ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hr _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨_, rfl, h ▸ hr⟩
  | _, _, .cons _ ht, i + 1, y, h => by
    simpa only [List.getElem?_cons_succ] using forall₂_getElem? ht i y (by simpa using h)

private theorem row_getElem? (g : Generated σ) (v : Vertex g.preexec) : g.rows[v.val]? = some (g.row v) := by
  simp [Generated.row]

theorem occurrence_row {ρ : CoreGuard.Bindings Sym σ} {idsOf : Ids} {e : Body a} {deps : DependencyCandidates}
    {g : Generated σ} (h : generate ρ idsOf e deps = some g) (v : Vertex g.preexec) :
    ∃ act, occurrence e g v = some ((g.row v).1, act) ∧ idsOf (g.row v).1 = some (g.entry v).id ∧
      Classifies (g.entry v).id act (g.entry v) := by
  obtain ⟨o, ho, hp, hid, hc⟩ := forall₂_getElem? (generate_exact ρ idsOf e deps g h).2 v.val _ (row_getElem? g v)
  obtain ⟨path, act⟩ := o
  simp only at hp hid
  subst hp
  exact ⟨act, ho, hid, hc⟩

theorem value_eq_some_iff {ρ : CoreGuard.Bindings Sym σ} {idsOf : Ids} {e : Body a}
    {deps : DependencyCandidates} {g : Generated σ} (h : generate ρ idsOf e deps = some g)
    (file : Program) (envAt : Path → Env) (v : Vertex g.preexec) (n : Int) (depth : Nat) :
    value file envAt e g v = some n ↔ ∃ act, occurrence e g v = some ((g.row v).1, act) ∧
      Classifies (g.entry v).id act (g.entry v) ∧ ∃ p, StoreOperand act p ∧
        evalUpdate ∅ (depth + 1) file p (envAt (g.row v).1) = .ok (.loaded (.specified (.integer n))) := by
  obtain ⟨act, ho, -, hc⟩ := occurrence_row h v
  simp only [value, ho, Option.bind_some]
  rw [evaluate_iff file _ act n depth]
  constructor
  · intro hp; exact ⟨act, rfl, hc, hp⟩
  · rintro ⟨act', he, -, hp⟩
    cases he
    exact hp

theorem value_form {ρ : CoreGuard.Bindings Sym σ} {idsOf : Ids} {e : Body a}
    {deps : DependencyCandidates} {g : Generated σ} (h : generate ρ idsOf e deps = some g)
    {file : Program} {envAt : Path → Env} {v : Vertex g.preexec} {n : Int}
    (hn : value file envAt e g v = some n) : ∃ o, (g.entry v).form = .store o := by
  obtain ⟨act, -, hc, p, hs, -⟩ := (value_eq_some_iff h file envAt v n 0).mp hn
  generalize (g.entry v).id = i at hc
  generalize g.entry v = ent at hc ⊢
  cases hs
  cases hc
  exact ⟨_, rfl⟩

theorem facts_of_write {τ : Type} [DecidableEq τ] {n : Nat} (d : LoadedValues.Snapshot n τ) (s : Fin n)
    (k : Int) (hw : d.write s = some (.scalar (.specified k))) :
    d.facts.wholeWriteUnspecified s = false ∧ ∀ r,
      d.facts.indexedWriteUnspecified r s = false ∧
      (d.facts.readEqIndexed r s = true ↔ ∃ rd, d.read r = some rd ∧ rd.payload.scalar = .specified k) := by
  have hi : ∀ r, d.indexed r s = some (.specified k) := fun r => by
    simp [LoadedValues.Snapshot.indexed, hw, LoadedValues.Write.indexed]
  refine ⟨by simp [LoadedValues.Snapshot.facts, hw, LoadedValues.Write.isUnspecified,
    LoadedValues.Scalar.isUnspecified], fun r => ⟨?_, ?_⟩⟩
  · simp [LoadedValues.Snapshot.facts, hi r, LoadedValues.Scalar.isUnspecified]
  · cases hr : d.read r <;> simp [LoadedValues.Snapshot.facts, hi r, hr]

end Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Proofs
