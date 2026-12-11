module

public import Silmaril.Logic.Lem.Library.Collections.Map.Defs
public import Mathlib.Data.Set.Finite.Basic
import Silmaril.Proofs.Logic.Lem.Library.Collections.Map

/-! # Observations, finite domains and target agreement for Lem maps -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Map

variable {K V W : Type} (m n : Table K V)

theorem domain_empty : domain (empty : Table K V) = ∅ := by ext; simp [domain, empty]

theorem domain_image (f : K → V → W) : domain (image f m) = domain m :=
  Proofs.domain_image m f

theorem domain_prefer : domain (prefer m n) = domain m ∪ domain n :=
  Proofs.domain_prefer m n

/-- Exact portability condition for the two target representations of union. -/
theorem prefer_comm_iff : prefer m n = prefer n m ↔ ∀ k ∈ domain m ∩ domain n, m k = n k :=
  Proofs.prefer_comm_iff m n

theorem domain_eq : Prod.fst '' graph m = domain m :=
  Proofs.domain_eq m

/-- Each key occurs with at most one value in a partial function's graph. -/
theorem graph_injOn : Set.InjOn Prod.fst (graph m) :=
  Proofs.graph_injOn m

theorem finite_graph_iff : (graph m).Finite ↔ (domain m).Finite :=
  Proofs.finite_graph_iff m

theorem finite_range (h : (domain m).Finite) : (range m).Finite :=
  ((finite_graph_iff m).mpr h).image _

variable [DecidableEq K] (s t : Finmap (fun _ : K => V)) (k : K) (v : V)

theorem domain_insert : domain (insert k v m) = {k} ∪ domain m :=
  Proofs.domain_insert m k v

theorem domain_delete : domain (delete k m) = domain m \ {k} :=
  Proofs.domain_delete m k

theorem read_empty : read (∅ : Finmap (fun _ : K => V)) = empty :=
  funext fun j => Finmap.lookup_empty j

theorem read_insert : read (s.insert k v) = insert k v (read s) :=
  Proofs.read_insert s k v

theorem read_erase : read (s.erase k) = delete k (read s) :=
  Proofs.read_erase s k

theorem read_union : read (s ∪ t) = prefer (read s) (read t) :=
  Proofs.read_union s t

/-- No finiteness of the key or value type is required. -/
theorem finite_domain_iff : (domain m).Finite ↔ ∃! s : Finmap (fun _ : K => V), read s = m :=
  Proofs.finite_domain_iff m

end Silmaril.Logic.Lem.Library.Collections.Map
