module

public import Silmaril.SSA.SameToken.Read.Defs
public import Silmaril.SSA.UniformTotal.Example.Defs

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.SameToken.Iteration

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open SameToken.Example (T K input region)
open TotalBounds.Example (Bit decrease decrease_smul)
open scoped Pointwise ProdAlg

noncomputable section

abbrev Γ : Ctx SSA.Std.sigD16 := [.base .lck, .base .loc]
abbrev J : SSA.Std.sigD16.LTy := .arr .unit
abbrev zero : Obs := .obs 0 ∅

theorem smul_input (π : FinPerm ℕ) (ℓ a : ℕ) (v : Val ℕ) :
    π • input ℓ a zero v = input (π ℓ) (π a) zero (π • v) := by
  unfold input
  exact Prod.ext (smul_cell π ℓ _) rfl

/-- The ghost records which invariant is attached to the same lock. -/
def index : T.parts.ty Bit → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def slice : CAssn T (Bit :: Γ) :=
  ⟨fun δ => {input δ.1.2 δ.1.1.2 zero (.num (index δ.2))}, fun π δ _ h => by
    rw [Set.mem_singleton_iff] at h ⊢
    rw [h, smul_input]
    rcases δ with ⟨γ, n | n⟩ <;> rfl⟩

/-- The post depends on the returned value, not the ghost. -/
def describes : CAssn T (.base SSA.Std.SBase.val :: Γ) :=
  ⟨fun δ => {input δ.1.2 δ.1.1.2 zero δ.2}, fun π δ _ h => by
    rw [Set.mem_singleton_iff] at h ⊢
    rw [h, smul_input]
    rfl⟩

def entry : LTyR T.parts (Bit :: Γ) J := .arr .unit slice.wk Fx.one
def result : LTyR T.parts Γ K := .arr _ describes Fx.one
def roundPost := LTyR.prod result.wk (entry.lower decrease decrease_smul)

/-- Ignore the unit argument and return the protected value on the left branch. -/
def body : CTm T Γ (Comp.all Γ) (.prod K J) (.lab J) :=
  .slet (.fst .stoup) (.lam region.wk)

def handler : CTm T Γ (Comp.all Γ) K (.lab K) := .stoup
def loop : CTm T Γ (Comp.all Γ) K (.lab J) := .fix handler body

end
end SSA.Pool.SameToken.Iteration
