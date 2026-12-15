module

public import Silmaril.SSA.Krishnaswami.Ghost.Fam.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ghost.Fam

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Fam.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Fam

variable {𝔸 : Type*} {A W : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) W]

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- A family is supported, as a function, by its support. -/
theorem funSupports (𝓟 : Fam 𝔸 A W) : FunSupports (↑(supp (𝔸 := 𝔸) 𝓟) : Set 𝔸) 𝓟.sat :=
  proof_funSupports 𝓟

theorem smul_mem {𝓟 : Fam 𝔸 A W} {π : FinPerm 𝔸} (hπ : ∀ a ∈ supp (𝔸 := 𝔸) 𝓟, π a = a) {a : A} {p : W}
    (hp : p ∈ 𝓟.sat a) : π • p ∈ 𝓟.sat (π • a) := by
  rw [← 𝓟.funSupports π hπ a]
  exact Set.smul_mem_smul_set hp

end Fam

section Supp

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

/-- `supp (π · x) = π (supp x)` -/
theorem supp_smul (π : FinPerm 𝔸) (x : X) :
    supp (π • x) = (supp x).map π.toEmbedding := by
  ext a
  rw [mem_supp_smul, FinPerm.mem_map]

omit [Infinite 𝔸] in
theorem Finset.map_sdiff_perm (π : FinPerm 𝔸) (s t : Finset 𝔸) :
    (s \ t).map π.toEmbedding = s.map π.toEmbedding \ t.map π.toEmbedding := by
  ext a
  simp only [Finset.mem_sdiff, FinPerm.mem_map]

/-- The names of a join are among those of its parts. -/
theorem supp_join_subset {W : Type*} [NomSepAlg 𝔸 W] {h g w : W} (hj : SepAlg.Join h g w) :
    supp (𝔸 := 𝔸) w ⊆ supp h ∪ supp g :=
  proof_supp_join_subset hj

end Supp

end SSA
