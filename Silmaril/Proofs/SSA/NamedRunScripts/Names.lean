module

public import Silmaril.SSA.NamedRunScripts.Defs
public import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Thms

/-! Exact cursor supports and equivariance for Krishnaswami's (T1) script. -/

public section

namespace SSA.NamedRunScripts.Proofs

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D H : Finset A} {i : ℕ} {π ρ : FinPerm A}

/-- The frame at a reached position uses only names exposed so far. -/
theorem frame_support (h : Visible w D) (live : ∀ k < i, w.active k) :
    Supports (↑(w.seen D i) : Set A) (w.frame i) := by
  cases i with
  | zero => exact h.initial
  | succ k => exact h.part k (live k (Nat.lt_succ_self k))

/-- A renamed cursor forces the images of all earlier names into any
finite support, even when the frame has forgotten some of them. -/
theorem cursor_names (h : Supports (↑H : Set A) (π • w.atPos D i)) :
    (w.seen D i).map π.toEmbedding ⊆ H := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  have hs : Supports (↑H : Set A) (π a) :=
    fun τ fix => agrees ((mul_smul τ π _).trans (h τ fix)) a ha
  have sub := supp_subset hs
  rw [supp_name] at sub
  exact sub (Finset.mem_singleton_self _)

/-- Exact least finite support at every position of a visible prefix. -/
theorem cursor_support_iff (h : Visible w D) (live : ∀ k < i, w.active k) :
    Supports (↑H : Set A) (π • w.atPos D i) ↔ (w.seen D i).map π.toEmbedding ⊆ H := by
  exact ⟨cursor_names, fun sub =>
    supports_mono sub (supports_map_smul π (supports_at (frame_support h live)))⟩

/-- A new spelling can be used at the next read exactly when it agrees
with the current spelling on all names exposed up to this cursor. -/
theorem cursor_eq_iff (h : Visible w D) (live : ∀ k < i, w.active k) :
    π • w.atPos D i = ρ • w.atPos D i ↔ ∀ a ∈ w.seen D i, π a = ρ a := by
  refine ⟨agrees, fun eq => ?_⟩
  have fix : ∀ a ∈ w.seen D i, (ρ⁻¹ * π) a = a := by
    intro a ha
    rw [FinPerm.mul_apply, eq a ha, FinPerm.inv_apply_self]
  have e := supports_at (frame_support h live) (ρ⁻¹ * π) fix
  simpa only [mul_smul, smul_inv_smul] using congrArg (ρ • ·) e

/-- The move relation and part projection are equivariant under every
finite permutation. No bound on the union of the names of the script is needed. -/
theorem named (h : Visible w D) : (observer w D).Named ∅ := by
  constructor
  · exact fun _ _ _ => rfl
  · intro τ _ x B N l b y r
    cases r with
    | mk i π live _ =>
      have m := Read.mk (D := D) (allow := fun _ => True) i (τ * π) live trivial
      simp only [mul_smul, map_mul_perm] at m
      exact m
  · intro _ _ _ _ _ _ r
    cases r with
    | mk i π live _ => exact Finset.map_subset_map.mpr (h.known i live)
  · intro s _ _ _ _ _ _ _ hx r
    cases r with
    | mk i π live _ =>
      have sub : (w.seen D (i+1)).map π.toEmbedding ⊆
          s ∪ (w.line i).made.map π.toEmbedding ∪ (π • (w.line i).label).given := by
        rw [Script.seen, Finset.map_union, Finset.map_union, MvLbl.given_smul]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left (cursor_names hx))
      exact ⟨supports_mono sub (supports_map_smul π (supports_at (h.part i live))),
        supports_mono sub (supports_map_smul π (h.label i live))⟩
  · intro _ _ _ _ _ _ r
    cases r with
    | mk i π live _ =>
      rw [MvLbl.made_smul]
      exact Finset.map_subset_map.mpr (h.fresh i live)

end SSA.NamedRunScripts.Proofs
