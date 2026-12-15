module

public import Silmaril.SSA.Krishnaswami.Tree.Action.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Action.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

namespace Raw

theorem proof_permStep_one : permStep (1 : FinPerm 𝔸) = (id : (Σ a : S.Act, S.R a) → _) := by
  funext ⟨⟨k, v⟩, r⟩
  change (⟨⟨k, (1 : FinPerm 𝔸) • v⟩, (1 : FinPerm 𝔸) • r⟩ : Σ a : S.Act, S.R a) = _
  rw [one_smul, one_smul]
  rfl

theorem proof_permStep_mul (π σ : FinPerm 𝔸) :
    permStep (π * σ) = (permStep π ∘ permStep σ : (Σ a : S.Act, S.R a) → _) := by
  funext ⟨⟨k, v⟩, r⟩
  change (⟨⟨k, (π * σ) • v⟩, (π * σ) • r⟩ : Σ a : S.Act, S.R a) =
    ⟨⟨k, π • σ • v⟩, π • σ • r⟩
  rw [mul_smul, mul_smul]

theorem proof_perm_mul (π σ : FinPerm 𝔸) (t : Raw S.R X) : perm (π * σ) t = perm π (perm σ t) := by
  funext p
  simp only [perm, mul_inv_rev, proof_permStep_mul, List.map_map, Part.map_map]
  congr 1
  funext l
  exact mul_smul π σ l

theorem proof_perm_wf (π : FinPerm 𝔸) {t : Raw S.R X} (h : Wf t) : Wf (perm π t) := by
  intro p s hd
  have hd' : (t (p.map (permStep π⁻¹) ++ [permStep π⁻¹ s])).Dom := by
    simpa [perm] using hd
  have := h _ _ hd'
  refine (Part.mem_map_iff _).2 ⟨_, this, ?_⟩
  rw [Sum.smul_inr, permStep_fst, smul_inv_smul]

theorem proof_perm_child (π : FinPerm 𝔸) (t : Raw S.R X) (s : Σ a : S.Act, S.R a) :
    child (perm π t) s = perm π (child t (permStep π⁻¹ s)) := rfl

theorem proof_child_perm_permStep (π : FinPerm 𝔸) (t : Raw S.R X) (s : Σ a : S.Act, S.R a) :
    child (perm π t) (permStep π s) = perm π (child t s) := by
  rw [proof_perm_child]
  have : permStep π⁻¹ (permStep π s) = s := by
    have := congrFun (proof_permStep_mul π⁻¹ π) s
    rw [inv_mul_cancel, proof_permStep_one] at this
    exact this.symm
  rw [this]

theorem proof_permStep_eq_self (π : FinPerm 𝔸) (a : S.Act) (b : S.R a) (ha : π • a = a)
    (hb : (π • (b : S.Ret a.kind) : S.Ret a.kind) = b) :
    permStep π (⟨a, b⟩ : Σ a : S.Act, S.R a) = ⟨a, b⟩ := by
  obtain ⟨k, v⟩ := a
  have hv : π • v = v := by
    have ha' : (⟨k, π • v⟩ : S.Act) = ⟨k, v⟩ := ha
    injection ha'
  change (⟨⟨k, π • v⟩, π • b⟩ : Σ a : S.Act, S.R a) = ⟨⟨k, v⟩, b⟩
  rw [hv, hb]

theorem proof_perm_bind (π : FinPerm 𝔸) (k : X → Raw S.R Y) (p : Path S.R) (t : Raw S.R X) :
    (bind k (p.map (permStep π⁻¹)) t).map (π • ·) =
      bind (fun x => perm π (k (π⁻¹ • x))) p (perm π t) := by
  induction p generalizing t with
  | nil =>
    have e0 : perm π t [] = (t []).map (π • ·) := rfl
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e0, e]
    · cases z <;> simp [bind, e, perm]
  | cons s p ih =>
    have e0 : perm π t [] = (t []).map (π • ·) := rfl
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e0, e]
    · cases z with
      | inl x => simp [bind, e, perm]
      | inr a =>
        simp only [List.map_cons, bind, e0, e, Part.map_some, Part.bind_some, Sum.smul_inr,
          Sum.elim_inr, proof_perm_child]
        exact ih _

theorem proof_perm_node (π : FinPerm 𝔸) (a : S.Act) (κ : S.R a → Raw S.R X) :
    perm π (node a κ) = node (π • a) fun r => perm π (κ (π⁻¹ • r : S.Ret a.kind)) := by
  funext p
  cases p with
  | nil => simp [perm, node]
  | cons s p =>
    obtain ⟨⟨k', v'⟩, r⟩ := s
    obtain ⟨k, v⟩ := a
    by_cases h' : (⟨k', v'⟩ : S.Act) = π • ⟨k, v⟩
    · cases h'
      have h : (permStep π⁻¹ (⟨⟨k, π • v⟩, r⟩ : Σ a : S.Act, S.R a)).1 = ⟨k, v⟩ :=
        inv_smul_smul π (⟨k, v⟩ : S.Act)
      have hc := ActSig.cast_ret (S := S) (k := k) (v := π⁻¹ • π • v) (v' := v) h (π⁻¹ • r)
      simp only [perm, List.map_cons, node, dite_eq_left h]
      have e : (⟨k, π • v⟩ : S.Act) = π • ⟨k, v⟩ := rfl
      rw [dite_eq_left e]
      congr 2
    · have h : ¬ (permStep π⁻¹ (⟨⟨k', v'⟩, r⟩ : Σ a : S.Act, S.R a)).1 = ⟨k, v⟩ := fun h =>
        h' (inv_smul_eq_iff.mp h)
      simp only [perm, List.map_cons, node, dite_eq_right h, dite_eq_right h', Part.map_none]

end Raw

end SSA
