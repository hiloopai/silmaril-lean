module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUpStd.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_lastVwPost_not_up {Fml : Type} [Nominal 𝔸 Fml] {l a : 𝔸} (hla : a ≠ l) (v₀ : Val 𝔸) :
    ¬ ∀ (D₁ D₂ : Finset 𝔸) (x : PUnit) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 (Mem 𝔸) Fml),
      D₁ ⊆ D₂ → (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ lastVwPost (Fml := Fml) l a D₁ →
      (x, V₂, q₂) ∈ lastVwPost (Fml := Fml) l a D₂ := by
  intro hcl
  have hW : (RA.View.zero : RA.View 𝔸) ≤ RA.View.zero.set a 1 := RA.View.zero_le _
  have e₁ : (onePart (Fml := Fml) l v₀ RA.View.zero).1.val l =
      some ⟨Hist.one 1 Nat.one_pos (v₀, RA.View.zero)⟩ := FMap.val_single_self l _
  have e₂ : (onePart (Fml := Fml) l v₀ (RA.View.zero.set a 1)).1.val l =
      some ⟨Hist.one 1 Nat.one_pos (v₀, RA.View.zero.set a 1)⟩ := FMap.val_single_self l _
  have hle : MLe (onePart (Fml := Fml) l v₀ RA.View.zero).1
      (onePart (Fml := Fml) l v₀ (RA.View.zero.set a 1)).1 := fun x => by
    show CLe ((FMap.single l _).val x) ((FMap.single l _).val x)
    rw [FMap.val_single, FMap.val_single]
    by_cases ex : x = l
    · rw [RA.ifp ex, RA.ifp ex]
      exact Hist.Le.one 1 Nat.one_pos v₀ hW
    · rw [RA.ifn ex, RA.ifn ex]
      exact cLe_refl Option.none
  have hcur : Cur ((RA.View.zero.set l 1).set a 1)
      (onePart (Fml := Fml) l v₀ (RA.View.zero.set a 1)).1 := fun l' h e => by
    by_cases hl' : l' = l
    · subst hl'
      obtain rfl : Hist.one 1 Nat.one_pos (v₀, RA.View.zero.set a 1) = h :=
        Excl.mk.inj (Option.some.inj (e₂.symm.trans e))
      rw [Hist.lastVw_one, Hist.lastTs_one, RA.View.set_ts_ne _ _ (Ne.symm hla),
        RA.View.set_ts_self]
      exact ⟨set_mono (RA.View.zero_le _) a 1, le_rfl⟩
    · have : (onePart (Fml := Fml) l v₀ (RA.View.zero.set a 1)).1.val l' = none :=
        FMap.val_single_of_ne hl' _
      exact absurd (this.symm.trans e) (by simp)
  have h₂ := hcl ∅ ∅ PUnit.unit _ _ _ _ subset_rfl
    (⟨le_rfl, hle, rfl, hcur⟩ : (msgOrder 𝔸).Up ((RA.View.zero.set l 1).set a 1)
      ((RA.View.zero.set l 1).set a 1) (onePart (Fml := Fml) l v₀ RA.View.zero)
      (onePart (Fml := Fml) l v₀ (RA.View.zero.set a 1)))
    (fun h e => by
      obtain rfl : Hist.one 1 Nat.one_pos (v₀, RA.View.zero) = h :=
        Excl.mk.inj (Option.some.inj (e₁.symm.trans e))
      rw [Hist.lastVw_one]
      rfl) _ e₂
  rw [Hist.lastVw_one, RA.View.set_ts_self] at h₂
  exact one_ne_zero h₂

end RAV

end SSA
