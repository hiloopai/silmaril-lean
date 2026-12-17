module

public import Silmaril.SSA.UniformTotal.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.RulesTotal.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TokSmul.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.TotalBounds.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

abbrev T := thr ℕ
abbrev Γ : Ctx SSA.Std.sigD16 := [.base .lck]
abbrev K : SSA.Std.sigD16.LTy := .arr .unit
abbrev Bit : SSA.Std.sigD16.Ty := .sum .unit .unit
abbrev R : T.Fml := ⟨.emp, 0⟩

/-- Both holdings own the same whole lock. Only the obligation token varies. -/
def holding (ℓ : ℕ) (o : Obs) : LPart ℕ (Heap ℕ) T.Fml :=
  (cell (Heap ℕ) ℓ (LCell.full true R), o)

theorem smul_holding (π : FinPerm ℕ) (ℓ : ℕ) (o : Obs) :
    π • holding ℓ o = holding (π ℓ) o := by
  unfold holding
  exact Prod.ext (smul_cell π ℓ _) rfl

def exactAt (o : Obs) : CAssn T Γ :=
  ⟨fun γ => {holding γ.2 o}, fun π γ _ eq => by
    rw [Set.mem_singleton_iff] at eq ⊢
    rw [eq, smul_holding]
    rfl⟩

/-- The right slice starts without the level of its held cell. -/
abbrev before := Obs.obs 1 ∅
abbrev after := Obs.obs 1 {0}

def token (o : Obs) : T.parts.ty Bit → Obs := Sum.elim (fun _ => o) (fun _ => before)

def slice (o : Obs) : CAssn T (Bit :: Γ) :=
  ⟨fun δ => (exactAt (token o δ.2)).sat δ.1, fun π δ q mem => by
    rcases δ with ⟨γ, n | n⟩ <;> exact (exactAt _).smul_mem π γ q mem⟩

/-- An actual strict decrease is available from right to left. -/
def decrease (i j : T.parts.ty Bit) : Prop := i = .inl () ∧ j = .inr ()

theorem decrease_smul (π : FinPerm ℕ) (i j : T.parts.ty Bit) (h : decrease i j) :
    decrease (π • i) (π • j) := by rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

def entry (o : Obs) : LTyR T.parts (Bit :: Γ) K := .arr .unit (slice o).wk Fx.one
def result (o : Obs) : LTyR T.parts Γ K := .arr .unit ((exactAt o).or (exactAt after)).wk Fx.one
def roundPost (o : Obs) := LTyR.prod (result o).wk ((entry o).lower decrease decrease_smul)

def body : CTm T Γ (Comp.all Γ) (.prod K K) (.lab K) := .fst .stoup
def handler : CTm T Γ (Comp.all Γ) K (.lab K) := .stoup
def loop : CTm T Γ (Comp.all Γ) K (.lab K) := .fix handler body

def done : CTm T Γ (Comp.all Γ) K .reg := .app .stoup .unit
def pre : CAssn T Γ := exactAt before
def out : LTyR T.parts Γ K := .arr .unit (exactAt after).wk Fx.one
def start : CAssn T Γ := (pre.and pre).star .emp
def goal : LTyR T.parts Γ K := ((out.and pre).star .emp).seq Fx.one

end
end SSA.Pool.TotalBounds.Example
