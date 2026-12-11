module

public import Silmaril.Logic.Lem.Library.Collections.Map.Defs
public import Mathlib.Data.Set.Finite.Basic

public section
namespace Silmaril.Logic.Lem.Library.Collections.Map.Proofs

variable {K V W : Type} (m n : Table K V)

theorem domain_image (f : K → V → W) : domain (image f m) = domain m := by
  ext k; simp [domain, image]

theorem domain_prefer : domain (prefer m n) = domain m ∪ domain n := by
  ext k; simp only [domain, prefer, Set.mem_ofPred_eq, Set.mem_union]
  cases m k <;> cases n k <;> simp

theorem prefer_comm_iff : prefer m n = prefer n m ↔ ∀ k ∈ domain m ∩ domain n, m k = n k := by
  rw [funext_iff]
  apply forall_congr'
  intro k
  simp only [prefer, domain, Set.mem_inter_iff, Set.mem_ofPred_eq]
  cases m k <;> cases n k <;> simp

theorem domain_eq : Prod.fst '' graph m = domain m := by
  ext k; simp [graph, domain, Option.isSome_iff_exists]

theorem graph_injOn : Set.InjOn Prod.fst (graph m) := by
  rintro ⟨k, v⟩ hv ⟨j, w⟩ hw rfl
  exact congrArg (Prod.mk k) (Option.some.inj (hv.symm.trans hw))

theorem finite_graph_iff : (graph m).Finite ↔ (domain m).Finite := by
  rw [← domain_eq]
  exact ⟨fun h => h.image _, fun h => h.of_finite_image (graph_injOn m)⟩

variable [DecidableEq K] (s t : Finmap (fun _ : K => V)) (k : K) (v : V)

theorem domain_insert : domain (insert k v m) = {k} ∪ domain m := by
  ext j
  by_cases e : j = k <;> simp [domain, insert, e]

theorem domain_delete : domain (delete k m) = domain m \ {k} := by
  ext j
  by_cases e : j = k <;> simp [domain, delete, e]

theorem read_insert : read (s.insert k v) = insert k v (read s) := by
  funext j
  by_cases e : j = k
  · subst j; simp [read, insert, Finmap.lookup_insert]
  · simp [read, insert, e, Finmap.lookup_insert_of_ne _ e]

theorem read_erase : read (s.erase k) = delete k (read s) := by
  funext j
  by_cases e : j = k
  · subst j; simp [read, delete, Finmap.lookup_erase]
  · simp [read, delete, e, Finmap.lookup_erase_ne e]

theorem read_union : read (s ∪ t) = prefer (read s) (read t) := by
  funext j
  change (s ∪ t).lookup j = (s.lookup j <|> t.lookup j)
  cases h : s.lookup j with
  | none => exact Finmap.lookup_union_right (Finmap.lookup_eq_none.mp h)
  | some x => exact (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h)).trans h

theorem finite_domain_iff : (domain m).Finite ↔ ∃! s : Finmap (fun _ : K => V), read s = m := by
  constructor
  · intro h
    let q := Finmap.keysLookupEquiv (β := fun _ : K => V)
    let s := q.symm ⟨(h.toFinset, m), fun i => h.mem_toFinset.symm⟩
    have e : read s = m := funext (Finmap.keysLookupEquiv_symm_apply_lookup _)
    exact ⟨s, e, fun t ht => Finmap.ext_lookup (congrFun (ht.trans e.symm))⟩
  · rintro ⟨s, rfl, _⟩
    have h : domain (read s) = ↑s.keys := Set.ext fun _ => Finmap.lookup_isSome
    rw [h]; exact s.keys.finite_toSet

end Silmaril.Logic.Lem.Library.Collections.Map.Proofs
