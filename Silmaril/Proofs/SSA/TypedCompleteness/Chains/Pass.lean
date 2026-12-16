module

public import Silmaril.SSA.TypedCompleteness.Chains.Defs

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Chains.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {l : sig.LTy} {r : RTm (model N) Γ l .reg} {γ : (model N).env Γ}
  {w : Heap N} {H K : (model N).lab l → Set (Heap N)} {j k : ℕ}

theorem chain_ren (hc : Chain r) (ρ : Ren Γ Δ) : Chain (r.ren ρ) := by
  induction hc generalizing Δ with
  | ret v => exact .ret _
  | alloc v _ ih => exact .alloc _ (ih _)

theorem pass_ren (hc : Chain r) (ρ : Ren Γ Δ) (δ : (model N).env Δ) :
    Pass k (r.ren ρ) δ w H ↔ Pass k r ((model N).renEnv ρ δ) w H := by
  induction hc generalizing Δ w with
  | ret v => simp only [RTm.ren, Pass, Model.val_ren]
  | alloc v _ ih =>
    have he (x : N) : (model N).renEnv (ρ.lift (A := .base SBase.loc)) (δ, x) =
        ((model N).renEnv ρ δ, x) := Model.renEnv_lift ..
    simp only [RTm.ren, Pass, Except, Model.val_ren, ih, he]

theorem pass_mono (hc : Chain r) (h : Pass j r γ w H) (bound : j ≤ k)
    (post : ∀ a, H a ⊆ K a) : Pass k r γ w K := by
  induction hc generalizing w with
  | ret v => exact post _ h
  | alloc v _ ih =>
    obtain ⟨D, hd, he⟩ := h
    exact ⟨D, hd.trans bound, fun x hx u hj => ih (he x hx u hj) post⟩

theorem pass_perm (hc : Chain r) (π : FinPerm N) (h : Pass k r γ w H)
    (post : ∀ a u, u ∈ H a → π • u ∈ K (π • a)) : Pass k r (π • γ) (π • w) K := by
  induction hc generalizing w with
  | ret v =>
    rw [Pass, (model N).val_smul]
    exact post _ _ h
  | alloc v _ ih =>
    obtain ⟨D, hd, he⟩ := h
    refine ⟨D.map π.toEmbedding, by simpa using hd, fun x hx u hj => ?_⟩
    rw [FinPerm.mem_map] at hx
    obtain ⟨x, rfl⟩ := (show ∃ y, π y = x from π.val.surjective x)
    rw [(model N).val_smul, ← Heap.smul_single] at hj
    have hj' := NomSepAlg.join_smul π⁻¹ hj
    simp only [inv_smul_smul] at hj'
    have hh := ih (he x (by simpa using hx) _ hj') post
    rwa [smul_inv_smul] at hh

theorem pass_frame (hc : Chain r) (h : Pass k r γ w H) {g u : Heap N} (hj : Join w g u)
    (post : ∀ a p q, p ∈ H a → Join p g q → q ∈ K a) : Pass k r γ u K := by
  induction hc generalizing w u with
  | ret v => exact post _ _ _ h hj
  | alloc v _ ih =>
    obtain ⟨D, hd, he⟩ := h
    refine ⟨D, hd, fun x hx q hq => ?_⟩
    obtain ⟨w', hw, hh⟩ := join_assoc (join_comm hj) (join_comm hq)
    exact ih (he x hx w' (join_comm hw)) (join_comm hh) post

end SSA.TypedCompleteness.Chains.Proofs
