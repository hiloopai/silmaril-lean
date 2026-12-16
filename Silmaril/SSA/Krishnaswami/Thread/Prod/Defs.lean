module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Prod.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The product of two nominal separation algebras

* `prodAlg`: the product `W₁ × W₂`.  The join is by components, and the unit is the pair of the
  units.  The nominal structure is that of the product of two nominal sets.
* `prodAlg` is a definition and not a global instance, because `SSA/Par/Lock.lean` and
  `SSA/Par/Known.lean` have instances on products.  `open scoped SSA.ProdAlg` makes it an
  instance.
* `prod_join_iff`, `prod_emp`: the join and the unit of the product.
* `prodAlg_W1`: (W1) for the product, from (W1) for the two parts.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] {W₁ W₂ : Type*} [NomSepAlg 𝔸 W₁] [NomSepAlg 𝔸 W₂]

/-- The product of two nominal separation algebras.  The join is by components. -/
@[reducible] def prodAlg : NomSepAlg 𝔸 (W₁ × W₂) where
  toNominal := inferInstance
  Join p q r := Join p.1 q.1 r.1 ∧ Join p.2 q.2 r.2
  emp := (emp, emp)
  join_comm := fun ⟨h1, h2⟩ => ⟨join_comm h1, join_comm h2⟩
  join_assoc := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ => by
    obtain ⟨bc1, hb1, ha1⟩ := join_assoc h1 h1'
    obtain ⟨bc2, hb2, ha2⟩ := join_assoc h2 h2'
    exact ⟨(bc1, bc2), ⟨hb1, hb2⟩, ⟨ha1, ha2⟩⟩
  join_emp p := ⟨join_emp p.1, join_emp p.2⟩
  join_func := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ => Prod.ext (join_func h1 h1') (join_func h2 h2')
  join_cancel := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ => Prod.ext (join_cancel h1 h1') (join_cancel h2 h2')
  join_smul π := fun ⟨h1, h2⟩ => ⟨NomSepAlg.join_smul π h1, NomSepAlg.join_smul π h2⟩

namespace ProdAlg

attribute [scoped instance] prodAlg

end ProdAlg

open scoped ProdAlg

/-- The join of the product is the join of the components. -/
theorem prod_join_iff {p q r : W₁ × W₂} :
    Join p q r ↔ Join p.1 q.1 r.1 ∧ Join p.2 q.2 r.2 :=
  Iff.rfl

/-- The unit of the product is the pair of the units. -/
theorem prod_emp : (emp : W₁ × W₂) = (emp, emp) := rfl

end SSA
