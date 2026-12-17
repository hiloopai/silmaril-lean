module

public import Silmaril.SSA.RoundNames.Repair.Defs
public import Silmaril.SSA.RoundNames.Access.Thms
import Silmaril.Proofs.SSA.RoundNames.Repair

public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] {S : ActSig}
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}

variable {p p' q q' z : Part 𝔸 (Heap 𝔸) Fml}

theorem join_layout (left : SameLayout p p') (right : SameLayout q q') (j : Join p q z) :
    ∃ z', Join p' q' z' ∧ SameLayout z z' :=
  Proofs.join_layout left right j

/-- Simultaneous value changes in arbitrarily many slots. -/
theorem product_layout {ι : Type*} [DecidableEq ι] {s : Finset ι} {f f' : ι → Part 𝔸 (Heap 𝔸) Fml}
    (same : ∀ i ∈ s, SameLayout (f i) (f' i)) (prod : BigJoin f s z) :
    ∃ z', BigJoin f' s z' ∧ SameLayout z z' :=
  Proofs.product_layout same prod

variable {σ τ : Cfg 𝔸 S (Heap 𝔸) Fml X} {g g' : Part 𝔸 (Heap 𝔸) Fml}

/-- Keep the table and slot keys fixed. Tree contents, outbox values
and heap values in every non-table slot can change together. -/
theorem fits_layout (fit : FitsAt sem σ g z) (tbl : τ.toTbl = σ.toTbl) (slots : τ.slots = σ.slots)
    (same : ∀ i ∈ σ.slots, SameLayout (σ.part g i) (τ.part g' i)) :
    ∃ z', FitsAt sem τ g' z' ∧ SameLayout z z' :=
  Proofs.fits_layout fit tbl slots same

/-- In the standard heap the same frames fit after changing only stored values. -/
theorem fits_env_iff (same : SameLayout g g') : Fits sem σ g ↔ Fits sem σ g' :=
  Proofs.fits_env_iff same

variable {a : 𝔸} {Q : Fml} {r r' : Part 𝔸 (Heap 𝔸) Fml}

/-- Exact criterion for an immediate repair by this side. The free
entry does not suffice. This side must own a share and the new
payload must satisfy the lock formula. -/
theorem repair_iff (fit : Fits sem σ g) (free : σ.lk.val a = some (Q, .free r))
    (same : SameLayout r r') :
    Repair sem σ g a Q r r' ↔ a ∈ g.2.2.1.dom ∧ r' ∈ sem Q :=
  Proofs.repair_iff fit free same

variable [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S (Heap 𝔸)}

/-- Realize the three moves in the native finite pool trace. This does
not impose the extra naming or scheduling policy of a given Env. -/
theorem repair_run (h : Repair sem σ g a Q r r') (D : Finset 𝔸) :
    ∃ g₁ g₂, Run M sem D σ g
      [(.node (.acquire a r), g₁), (.quiet, g₂), (.node (.release a r'), g)]
      D (σ.withTbl (σ.toTbl.lkIns a (Q, .free r'))) g :=
  Proofs.repair_run h D

end SSA.Pool.RoundNames
