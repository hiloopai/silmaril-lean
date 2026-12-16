module

public import Silmaril.SSA.ConcurrentCompleteness.Thms

/-! Test of existential hiding in Neel Krishnaswami's *ssa-v2*, concurrent
model §5.12. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Witness

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable (A : Type) [DecidableEq A] [Infinite A]

/-- The witness knows every name in the owned heap. -/
def pre : CAssn (thr A) [.base .lck] where
  sat γ := {q | supp (𝔸 := A) q.1.1 ⊆ supp γ}
  smul_mem π γ q h := by
    change supp (π • q.1.1) ⊆ supp (π • γ)
    rw [supp_smul, supp_smul, Finset.map_subset_map]
    exact h

/-- The returned lock must be fresh for the heap. -/
def fresh : CAssn (thr A) [.base .lck] where
  sat γ := {q | Disjoint (supp (𝔸 := A) q.1.1) (supp γ)}
  smul_mem π γ q h := by
    change Disjoint (supp (π • q.1.1)) (supp (π • γ))
    rw [supp_smul, supp_smul, Finset.disjoint_map]
    exact h

def exit : LTyR (thr A).parts [] (.arr (.base .lck)) := .arr _ (fresh A) Fx.one

/-- Reuse the standard term allocating a lock with the empty invariant. -/
abbrev term := ConcurrentCompleteness.region A 0

/-- Remove only the bound on the part's support from `CValidReg`. -/
def envOnly {Γ : Ctx sig} {l : sig.LTy} (L : LTyR (thr A).parts Γ l)
    (r : CTm (thr A) Γ l .reg) (P : CAssn (thr A) Γ) : Prop :=
  ∀ γ : (model A).env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset A,
    supp γ ⊆ D → SafeAt L γ D (r.den γ) q

end
end SSA.ConcurrentAudit.Witness
