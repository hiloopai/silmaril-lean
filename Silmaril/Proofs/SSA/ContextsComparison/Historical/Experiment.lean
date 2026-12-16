module

public import Silmaril.SSA.ContextsComparison.Historical.Defs

/-! # Coverage with the removed absence test and its exclusion by the run token -/

public section

namespace SSA.ContextsComparison.Historical.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 W F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
  {sem : F → Set (Part 𝔸 W F)} {q : F} {a b : 𝔸}

theorem split (hne : a ≠ b) : Join (hdl W b q) (hdl W a q) (owned W q a b) := by
  apply join_hdl_of_not_mem
  simpa only [hdl, FMap.dom_single, Finset.mem_singleton] using hne

private theorem initial (he : emp ∈ sem q) : Fits sem (table W q a b) (owned W q a b) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
  · intro i
    simp only [owned, table, FMap.val_insert, FMap.val_single]
    split <;> simp_all
  · intro i q' x hx
    simp only [table, FMap.val_insert, FMap.val_single] at hx
    split at hx
    · cases hx
      exact ⟨rfl, he⟩
    · split at hx <;> cases hx

private theorem after (hne : a ≠ b) : Fits sem ((table W q a b).thDel a) (hdl W b q) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
  · intro i
    by_cases ha : i = a
    · subst i
      simp [hdl, Tbl.thDel, hne]
    · simp only [hdl, Tbl.thDel, table, FMap.val_erase_of_ne _ ha,
        FMap.val_insert_of_ne _ ha, FMap.val_single]
      split <;> rfl
  · intro i q' x hx
    by_cases ha : i = a
    · subst i
      simp [Tbl.thDel] at hx
    · simp only [Tbl.thDel, table, FMap.val_erase_of_ne _ ha,
        FMap.val_insert_of_ne _ ha, FMap.val_single] at hx
      split at hx <;> cases hx

/-- No finite prefix starting with the wait can reach the observer's marked state. -/
private theorem blocked (hne : a ≠ b) (xs : List (Cmd 𝔸)) :
    ¬ Sees sem a (table W q a b) (owned W q a b) (.join b :: xs) := by
  intro h
  cases h with
  | gone _ h => simp [table] at h
  | join _ h _ =>
    obtain ⟨_, _, _, hx, _⟩ := h.join_inv
    simp [table, hne.symm] at hx

theorem join_join (hne : a ≠ b) (he : emp ∈ sem q) :
    Sees sem a (table W q a b) (owned W q a b) [.join a, .join b] ∧
    ¬ Sees sem a (table W q a b) (owned W q a b) [.join b, .join a] := by
  refine ⟨.join (initial he) (.join a q emp (split hne) (FMap.val_insert_self _ _ _) (join_emp _))
    (.gone (after hne) (FMap.val_erase_self _ _)), blocked hne _⟩

theorem detach_join (hne : a ≠ b) (he : sem q = {emp}) :
    Sees sem a (table W q a b) (owned W q a b) [.detach a, .join b] ∧
    ¬ Sees sem a (table W q a b) (owned W q a b) [.join b, .detach a] := by
  have hem : ∀ x ∈ sem q, x = emp := by simp [he]
  refine ⟨.detach (initial (by simp [he]))
    (.detach a q (.stopped emp) (split hne) hem (FMap.val_insert_self _ _ _) rfl)
    (.gone (after hne) (FMap.val_erase_self _ _)), blocked hne _⟩

theorem stop_needs_token {t t' : Tbl 𝔸 W F} {g g' r : Part 𝔸 W F}
    (h : EAct sem t g (.stop a r) t' g') : ∃ q : F, g.2.2.2.val a = some ⟨q⟩ := by
  cases h with
  | stop _ q _ hj _ _ => exact ⟨q, runTok_sub (.of_join_right hj)⟩
  | gone _ q _ hj _ _ => exact ⟨q, runTok_sub (.of_join_right hj)⟩
  | node h _ => exact h.elim

variable {S : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {D : Finset 𝔸}

private theorem safe_cons (d : Bool) (ha : a ∈ D) (he : sem q = {emp})
    {xs : List (Cmd 𝔸)} {u p : Part 𝔸 W F} (hj : Join u (hdl W a q) p)
    (hc : SafeRet M sem D (code xs) u) :
    SafeRet M sem D (code (command d a :: xs)) p := by
  have sup : Supports (↑D : Set 𝔸) (code (S := S) (F := F) (command d a :: xs)) := by
    intro π hπ
    have hfix := hπ a ha
    cases d
    · change π • joinN a (code xs) = joinN a (code xs)
      refine (Tree.smul_node_mk (S := thrSigF 𝔸 F S) π (.inr .join) a _).trans ?_
      change joinN (π a) (π • code xs) = _
      rw [hfix, hc.supports π hπ]
    · change π • detachN a (code xs) = detachN a (code xs)
      refine (Tree.smul_node_mk (S := thrSigF 𝔸 F S) π (.inr .detach) a _).trans ?_
      change detachN (π a) (π • code xs) = _
      rw [hfix, hc.supports π hπ]
  have hem : ∀ x ∈ sem q, x = emp := by simp [he]
  cases d
  · refine Machine.safeD_join sup hj fun x hx y hxy => ?_
    obtain rfl := hem x hx
    obtain rfl := join_func (join_emp u) hxy
    rw [NomSepAlg.supp_emp, Finset.union_empty]
    exact hc
  · exact Machine.safeD_detach sup hj hem hc

theorem both_safe (M : Machine 𝔸 S W) (d : Bool) (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b)
    (he : sem q = {emp}) :
    SafeRet M sem D (code [command d a, .join b]) (owned W q a b) ∧
    SafeRet M sem D (code [.join b, command d a]) (owned W q a b) := by
  have hr : SafeRet M sem D (code []) emp := Machine.safeD_ret (fun π _ => Tree.smul_ret π ()) trivial
  exact ⟨safe_cons d ha he (split hne) (safe_cons false hb he (join_comm (join_emp _)) hr),
    safe_cons false hb he (join_comm (split hne)) (safe_cons d ha he (join_comm (join_emp _)) hr)⟩

end SSA.ContextsComparison.Historical.Proofs
