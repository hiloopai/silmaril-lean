module

public import Silmaril.SSA.RunEffects.Equivariance.Defs

/-!
# Transporting the name discipline of an observer

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his run order at `1df3cb17934d33043540b19d20eeca6dc938c1b3`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

namespace Proofs.Equivariance

theorem given_map (π : FinPerm A) (l : MvLbl A W F X) :
    (π • l).given = l.given.map π.toEmbedding := by
  cases l with
  | quiet => rfl
  | node l => cases l <;> simp [MvLbl.given, Lbl.given, map_supp]
  | cont => simp [MvLbl.given, Finset.map_union, map_supp]

omit [DecidableEq A] [Infinite A] in
theorem fixes_conj {D : Finset A} (π ρ : FinPerm A)
    (h : ∀ a ∈ D.map π.toEmbedding, ρ a = a) : ∀ a ∈ D, (π⁻¹ * ρ * π) a = a := by
  intro a ha
  rw [FinPerm.mul_apply, FinPerm.mul_apply, h (π a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩),
    FinPerm.inv_apply_self]

omit [DecidableEq A] [Infinite A] in
theorem map_conj (π ρ : FinPerm A) (B : Finset A) :
    (B.map π⁻¹.toEmbedding).map (π⁻¹ * ρ * π).toEmbedding =
      (B.map ρ.toEmbedding).map π⁻¹.toEmbedding := by
  rw [Finset.map_map, Finset.map_map]
  congr 1
  ext a
  simp

theorem named {D : Finset A} (h : E.Named D) (π : FinPerm A) :
    (E.permuted π).Named (D.map π.toEmbedding) where
  part ρ fix q := by
    change E.Q at q
    change π • E.part (π⁻¹ • (ρ • (q : E.Q))) = ρ • (π • E.part (π⁻¹ • q))
    have eq := h.part _ (fixes_conj π ρ fix) (π⁻¹ • q)
    simpa only [mul_smul, smul_inv_smul] using congrArg (π • ·) eq
  move ρ fix q B N l bit q' mv := by
    change E.Q at q q'
    have eq := h.move _ (fixes_conj π ρ fix) _ _ _ _ _ _ mv
    change E.move (π⁻¹ • (ρ • (q : E.Q))) _ _ _ _ (π⁻¹ • (ρ • (q' : E.Q)))
    simpa only [mul_smul, smul_inv_smul, map_conj] using eq
  known _ _ _ _ _ _ mv := Finset.map_subset_map.mp (h.known _ _ _ _ _ _ mv)
  made U q B N l bit q' sub sup mv := by
    change E.Q at q q'
    have inc := (Finset.map_subset_map (f := π⁻¹.toEmbedding)).mpr sub
    rw [FinPerm.map_map_inv] at inc
    obtain ⟨next, lbl⟩ := h.made _ _ _ _ _ _ _ inc (supports_map_smul π⁻¹ sup) mv
    rw [given_map, ← Finset.map_union, ← Finset.map_union] at next lbl
    have x := supports_map_smul π next
    have y := supports_map_smul π lbl
    rw [FinPerm.map_inv_map, smul_inv_smul] at x y
    exact ⟨x, y⟩
  fresh _ _ _ _ _ _ mv := by
    have inc := h.fresh _ _ _ _ _ _ mv
    rw [MvLbl.made_smul] at inc
    exact Finset.map_subset_map.mp inc

theorem start {D : Finset A} {T : Tbl A W F} {t : A} {p : Part A W F} {o : Option F} {q : E.Q}
    (st : Start E D T t p o q) (π : FinPerm A) :
    Start (E.permuted π) (D.map π.toEmbedding) (π • T) (π t) (π • p) (π • o) (π • q) where
  env := named st.env π
  id := Finset.mem_map.mpr ⟨t, st.id, rfl⟩
  tbl := supports_map_smul π st.tbl
  part := by rw [← map_supp]; exact Finset.map_subset_map.mpr st.part
  tok Q h := by
    cases o with
    | none => cases h
    | some P =>
      have eq : π • P = Q := Option.some.inj h
      rw [← eq, ← map_supp]
      exact Finset.map_subset_map.mpr (st.tok P rfl)
  state := supports_map_smul π st.state

theorem one (π : FinPerm A) (T : Tbl A W F) (t : A) (c : Tree (thrSigF A F S).R X)
    (p : Part A W F) (o : Option F) :
    π • Cfg.one T t c p o = Cfg.one (π • T) (π t) (π • c) (π • p) (π • o) := by
  have tok : π • tokOne t o = tokOne (π t) (π • o) := by
    cases o with
    | none => exact FMap.smul_empty π
    | some Q => exact FMap.smul_single π t Q
  simp only [Cfg.one, Cfg.smul_mk, FMap.smul_single, tok, FMap.smul_empty, NomSepAlg.smul_emp]
  rfl

end Proofs.Equivariance

end SSA.Pool
