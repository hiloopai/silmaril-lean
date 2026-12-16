module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Continuity
public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Represent

/-! # Finite stages of real loops and their equivariant natural-number variant -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open RestrictiveExits.Proofs (Carries sum_le represent represent_at)

variable (B : sig.Ty) (t : Lbl sig Γ (.prod k m) m) (K : LTyR (thr 𝔸).parts Γ k)

private theorem stage_inc (γ : (I).env Γ) : Monotone (stage (specs 𝔸) B t γ K) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact fun _ _ h => h.elim
  | succ _ ih => exact mono (t.emb T) γ (sum_le le_rfl ih)

private theorem stage_perm (π : FinPerm 𝔸) (γ : (I).env Γ) (i : ℕ) :
    Carries π (stage (specs 𝔸) B t γ K i) (stage (specs 𝔸) B t (π • γ) K i) := by
  induction i with
  | zero => exact fun _ _ h => h.elim
  | succ _ ih =>
    apply perm
    rintro (x | x)
    · exact LTyR.at_smul_mem π K γ x
    · exact ih x

theorem stages (γ : (I).env Γ) :
    twp (specs 𝔸) B ((LTm.fix .stoup t).emb T) γ (K.at γ) =
      collect (stage (specs 𝔸) B t γ K) := by
  let M := stage (specs 𝔸) B t γ K
  let F := fun N => twp (specs 𝔸) B (t.emb T) γ (Sum.elim (K.at γ) N)
  change least F = collect M
  have hF : Monotone F := fun _ _ h => mono _ γ (sum_le le_rfl h)
  apply le_antisymm
  · apply induction_le
    have a : Chain (supp γ) M := by
      refine ⟨stage_inc B t K γ, fun π e i => ?_⟩
      have h := stage_perm B t K π γ i
      rwa [smul_eq_of_fixes_supp e] at h
    have c : Chain (supp γ) (fun _ : ℕ => K.at γ) := by
      refine ⟨fun _ _ _ => le_rfl, fun π e _ => ?_⟩
      have h := LTyR.at_smul_mem π K γ
      rwa [smul_eq_of_fixes_supp e] at h
    have h := compact (B := B) (t.emb T) γ (c.pair a)
    rw [← collect_pair] at h
    refine (mono _ γ (sum_le (into (fun _ => K.at γ) 0) le_rfl)).trans (h.trans ?_)
    exact fun _ _ ⟨i, p⟩ => ⟨i + 1, p⟩
  · have all (i : ℕ) : M i ≤ least F := by
      induction i with
      | zero => exact fun _ _ h => h.elim
      | succ _ ih => exact (hF ih).trans (unroll hF).ge
    exact fun x _ ⟨i, h⟩ => all i x h

abbrev rankTy : sig.Ty := .base .val

def rank : (thr 𝔸).parts.ty rankTy → ℕ
  | .num i => i
  | .name _ => 0

theorem rank_perm (π : FinPerm 𝔸) (v : (thr 𝔸).parts.ty rankTy) : rank (π • v) = rank v := by
  cases v <;> rfl

def smaller (i j : (thr 𝔸).parts.ty rankTy) := rank i < rank j

theorem invariant (π : FinPerm 𝔸) (i j : (thr 𝔸).parts.ty rankTy) (e : smaller i j) :
    smaller (π • i) (π • j) := by cases i <;> cases j <;> exact e

theorem wellFounded : WellFounded (smaller (𝔸 := 𝔸)) := (measure rank).wf

def stagesAt : LTyR (thr 𝔸).parts (rankTy :: Γ) m :=
  represent m (fun y => stage (specs 𝔸) B t y.1 K (rank y.2))
    (fun π y => by
      change Carries π _ (stage (specs 𝔸) B t (π • y.1) K (rank (π • y.2)))
      rw [rank_perm]
      exact stage_perm B t K π y.1 (rank y.2))

theorem stages_at (γ : (I).env Γ) (i : (thr 𝔸).parts.ty rankTy) :
    (stagesAt B t K).at (γ, i) = stage (specs 𝔸) B t γ K (rank i) :=
  represent_at _ _ _

theorem stages_ex (γ : (I).env Γ) :
    (stagesAt B t K).ex.at γ = twp (specs 𝔸) B ((LTm.fix .stoup t).emb T) γ (K.at γ) := by
  rw [stages]
  funext x
  rw [LTyR.at_ex]
  ext w
  constructor
  · rintro ⟨i, h⟩
    rw [stages_at] at h
    exact ⟨rank i, h⟩
  · rintro ⟨i, h⟩
    refine ⟨.num i, ?_⟩
    rw [stages_at]
    exact h

theorem decrease :
    Admitted (specs 𝔸) B (.prod K.wk ((stagesAt B t K).lower smaller invariant)) t.wk (stagesAt B t K) := by
  rintro ⟨γ, i⟩
  simp only [entries, LTm.wk, LTm.emb_ren, twp_ren]
  rw [stages_at B t K γ i, (model 𝔸).renEnv_wk, Proofs.prod_at, Proofs.wk_at]
  cases e : rank i with
  | zero => exact fun _ _ h => h.elim
  | succ j =>
    apply mono (t.emb T) γ (sum_le le_rfl ?_)
    intro x w h
    rw [LTyR.at_lower]
    refine ⟨.num j, ?_, ?_⟩
    · change j < rank i; omega
    · rw [stages_at]; exact h

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
