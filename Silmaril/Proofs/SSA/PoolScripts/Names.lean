module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Thms

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

theorem seen_mono (w : Script A W F X) (D : Finset A) : Monotone (w.seen D) := by
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left.trans Finset.subset_union_left

omit [DecidableEq A] [Infinite A] in
theorem map_id (B : Finset A) : B.map (1 : FinPerm A).toEmbedding = B := by
  exact Finset.map_refl

theorem read_id {allow : FinPerm A → Prop} (ok : allow 1) (h : w.active i) :
    Read w D allow (w.atPos D i) (w.line i).made (w.line i).learnt
      (w.line i).label true (w.atPos D (i+1)) := by
  simpa only [map_id, one_smul] using (Read.mk (D := D) i 1 h ok)

theorem agrees (h : π • w.atPos D i = ρ • w.atPos D i) :
    ∀ a ∈ w.seen D i, π a = ρ a := by
  intro a ha
  have e := congrArg (fun v => v.image a) h
  change π • (if a ∈ w.seen D i then some a else none) =
    ρ • (if a ∈ w.seen D i then some a else none) at e
  rw [ite_eq_left ha] at e
  exact Option.some.inj e

theorem supports_at (h : Supports (↑(w.seen D i) : Set A) (w.frame i)) :
    Supports (↑(w.seen D i) : Set A) (w.atPos D i) := by
  intro π hπ
  refine congrArg₂ (Cursor.mk i) (h π hπ) (funext fun a => ?_)
  change π • (if a ∈ w.seen D i then some a else none) = if a ∈ w.seen D i then some a else none
  split
  · rename_i ha
    exact congrArg some (hπ a ha)
  · rfl

private theorem seen_subset {G : Finset A} (h : Supports (↑G : Set A) (π • w.atPos D i)) :
    (w.seen D i).map π.toEmbedding ⊆ G := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  have hx : Supports (↑G : Set A) (π a) := by
    intro ρ hρ
    exact agrees ((mul_smul ρ π _).trans (h ρ hρ)) a ha
  have hs := supp_subset hx
  rw [supp_name] at hs
  exact hs (Finset.mem_singleton_self _)

theorem named (h : Visible w D) : (w.test D).Named D := by
  constructor
  · exact fun _ _ _ => rfl
  · intro ρ hρ v B N l b v' hr
    cases hr with
    | mk i π hi hπ =>
      have fix : ∀ a ∈ D, (ρ * π) a = a := by
        intro a ha
        rw [FinPerm.mul_apply, hπ a ha, hρ a ha]
      have hread :=
        (Read.mk (D := D) (allow := fun τ => ∀ a ∈ D, τ a = a) i (ρ * π) hi fix)
      simp only [mul_smul, map_mul_perm] at hread
      exact hread
  · intro _ _ _ _ _ _ hr
    cases hr with
    | mk i π hi _ => exact Finset.map_subset_map.mpr (h.known i hi)
  · intro G _ _ _ _ _ _ _ hv hr
    cases hr with
    | mk i π hi _ =>
      have hs := seen_subset hv
      have bound : (w.seen D (i+1)).map π.toEmbedding ⊆
          G ∪ (w.line i).made.map π.toEmbedding ∪ (π • (w.line i).label).given := by
        rw [Script.seen, Finset.map_union, Finset.map_union, MvLbl.given_smul]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hs)
      exact ⟨supports_mono bound (supports_map_smul π (supports_at (h.part i hi))),
        supports_mono bound (supports_map_smul π (h.label i hi))⟩
  · intro _ _ _ _ _ _ hr
    cases hr with
    | mk i π hi _ =>
      rw [MvLbl.made_smul]
      exact Finset.map_subset_map.mpr (h.fresh i hi)

theorem visible_iff (down : ∀ i, w.active (i+1) → w.active i) :
    Visible w D ↔ (w.test D).Named D ∧ Supports (↑D : Set A) (w.atPos D 0) := by
  refine ⟨fun h => ⟨named h, supports_at (i := 0) h.initial⟩, ?_⟩
  rintro ⟨hn, h₀⟩
  have rd : ∀ i, w.active i → (w.test D).move (w.atPos D i) (w.line i).made (w.line i).learnt
      (w.line i).label true (w.atPos D (i+1)) := fun _ h => read_id (fun _ _ => rfl) h
  have next : ∀ i, w.active i → Supports (↑(w.seen D (i+1)) : Set A) (w.atPos D (i+1)) ∧
      Supports (↑(w.seen D (i+1)) : Set A) (w.line i).label := by
    intro i
    induction i with
    | zero => exact fun h => hn.made _ _ _ _ _ _ _ (Finset.Subset.refl D) h₀ (rd _ h)
    | succ i ih =>
      intro h
      exact hn.made _ _ _ _ _ _ _ (seen_mono w D (Nat.zero_le _)) (ih (down i h)).1 (rd _ h)
  exact ⟨fun π h => congrArg Cursor.part (h₀ π h), fun i h => hn.known _ _ _ _ _ _ (rd i h),
    fun i h => hn.fresh _ _ _ _ _ _ (rd i h), fun i h π hπ => congrArg Cursor.part ((next i h).1 π hπ),
    fun i h => (next i h).2⟩

omit [DecidableEq A] [Infinite A] in
theorem eq_on {Y : Type*} [MulAction (FinPerm A) Y] {y : Y} (hy : Supports (↑D : Set A) y)
    (h : ∀ a ∈ D, π a = ρ a) : π • y = ρ • y := by
  have fix : ∀ a ∈ D, (ρ⁻¹ * π) a = a := by
    intro a ha
    rw [FinPerm.mul_apply, h a ha, FinPerm.inv_apply_self]
  have e := hy _ fix
  simpa only [mul_smul, smul_inv_smul] using congrArg (ρ • ·) e

omit [DecidableEq A] [Infinite A] in
theorem map_eq_on (h : ∀ a ∈ D, π a = ρ a) : D.map π.toEmbedding = D.map ρ.toEmbedding := by
  ext b
  simp only [Finset.mem_map]
  constructor <;> rintro ⟨a, ha, rfl⟩
  · exact ⟨a, ha, (h a ha).symm⟩
  · exact ⟨a, ha, h a ha⟩

theorem event_agrees (h : Visible w D) (hi : w.active i)
    (he : π • w.atPos D (i+1) = ρ • w.atPos D (i+1)) :
    (w.line i).made.map π.toEmbedding = (w.line i).made.map ρ.toEmbedding ∧
      π • (w.line i).label = ρ • (w.line i).label := by
  refine ⟨map_eq_on (fun a ha => agrees he a ?_), eq_on (h.label i hi) (agrees he)⟩
  exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)

end SSA.PoolScripts.Proofs
