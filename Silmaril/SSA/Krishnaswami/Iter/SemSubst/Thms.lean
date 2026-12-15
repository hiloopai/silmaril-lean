module

public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Iter.SemSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/SemSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: pure terms and substitution (proofs.md §3.2, §3.3)

* `interp_up` (Lemma 3.2): a pure term denotes the pure computation of its `V`-denotation.
* `interp_ren`, `interp_subst` (Lemma S): renaming and substitution are reindexing.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-! ## Renamings -/

@[reassoc (attr := simp)]
theorem ren_var {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (x : Var Γ A) :
    I.ren ρ ≫ I.var x = I.var (ρ x) :=
  proof_ren_var I ρ x

theorem ren_succ {Γ Δ : Ctx S} {B : S.Ty} (ρ : Ren Γ Δ) :
    I.ren (fun _ x => Var.s (B := B) (ρ x)) = fst _ _ ≫ I.ren ρ :=
  proof_ren_succ I ρ

@[simp]
theorem ren_lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    I.ren (ρ.lift (A := A)) = I.ren ρ ▷ I.ty A :=
  proof_ren_lift I ρ

@[simp]
theorem ren_id (Γ : Ctx S) : I.ren (Ren.id Γ) = 𝟙 _ :=
  proof_ren_id I Γ

@[simp]
theorem ren_wk {Γ : Ctx S} {A : S.Ty} : I.ren (Ren.wk : Ren Γ (A :: Γ)) = fst _ _ :=
  proof_ren_wk I

@[simp]
theorem ren_wk_wk {Γ : Ctx S} {A B : S.Ty} :
    I.ren (Ren.wk.comp Ren.wk : Ren Γ (A :: B :: Γ)) = fst _ _ ≫ fst _ _ :=
  proof_ren_wk_wk I

@[simp]
theorem ren_comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    I.ren (ρ.comp ρ') = I.ren ρ' ≫ I.ren ρ :=
  proof_ren_comp I ρ ρ'

/-- Renaming a pure term precomposes its denotation. -/
theorem interpP_ren : {Γ Δ : Ctx S} → {A : S.Ty} → (ρ : Ren Γ Δ) → (v : Tm S .pure Γ A) →
    I.interpP (v.ren ρ) = I.ren ρ ≫ I.interpP v :=
  @proof_interpP_ren V _ _ _ S K I

/-- Renaming a term reindexes its denotation (Lemma S for renamings). -/
theorem interp_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (a : Tm S ε Γ A) :
    I.interp (a.ren ρ) = K.reidx (I.ren ρ) (I.interp a) :=
  proof_interp_ren I ρ a

/-! ## Pure terms (Lemma 3.2) -/

/-- Lemma 3.2: a pure term, used at any effect, denotes the pure computation `⌈⟦v⟧ₚ⌉`. -/
theorem interp_up : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    I.interp (v.up : Tm S ε Γ A) = K.pure (I.interpP v) :=
  @proof_interp_up V _ _ _ S K I

/-- A pure term denotes a pure computation. -/
theorem interp_pure {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    I.interp v = K.pure (I.interpP v) := by
  simpa using I.interp_up (ε := .pure) v

/-! ## Substitutions (Lemma S) -/

@[reassoc (attr := simp)]
theorem subst_var {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (x : Var Γ A) :
    I.subst σ ≫ I.var x = I.interpP (σ x) :=
  proof_subst_var I σ x

theorem subst_succ {Γ Δ : Ctx S} {B : S.Ty} (σ : Subst Γ Δ) :
    I.subst (fun _ x => (σ x).wk (B := B)) = fst _ _ ≫ I.subst σ :=
  proof_subst_succ I σ

@[simp]
theorem subst_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    I.subst (σ.lift (A := A)) = I.subst σ ▷ I.ty A :=
  proof_subst_lift I σ

@[simp]
theorem subst_id (Γ : Ctx S) : I.subst (Subst.id Γ) = 𝟙 _ :=
  proof_subst_id I Γ

@[simp]
theorem subst_wk {Γ : Ctx S} {A : S.Ty} : I.subst (Subst.wk : Subst Γ (A :: Γ)) = fst _ _ :=
  proof_subst_wk I

@[simp]
theorem subst_cons {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    I.subst (σ.cons v) = lift (I.subst σ) (I.interpP v) :=
  proof_subst_cons I σ v

@[simp]
theorem subst_wk₂ {Γ : Ctx S} {A B : S.Ty} :
    I.subst (Subst.wk₂ : Subst Γ (B :: A :: Γ)) = fst _ _ ≫ fst _ _ :=
  proof_subst_wk₂ I

@[simp]
theorem subst_pair {Γ : Ctx S} {A B : S.Ty} :
    I.subst (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)) =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) :=
  proof_subst_pair I

/-- Substituting in a pure term precomposes its denotation. -/
theorem interpP_subst : {Γ Δ : Ctx S} → {A : S.Ty} → (σ : Subst Γ Δ) → (v : Tm S .pure Γ A) →
    I.interpP (v.subst σ) = I.subst σ ≫ I.interpP v :=
  @proof_interpP_subst V _ _ _ S K I

/-- Lemma S: substituting in a term reindexes its denotation. -/
theorem interp_subst {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (a : Tm S ε Γ A) :
    I.interp (a.subst σ) = K.reidx (I.subst σ) (I.interp a) :=
  proof_interp_subst I σ a

end Interp

end SSA
