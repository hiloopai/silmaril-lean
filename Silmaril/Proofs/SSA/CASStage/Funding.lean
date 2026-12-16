module

public import Silmaril.SSA.CASStage.Defs

public section
namespace SSA.CASStage.Proofs

open Nom SepAlg RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel OpSpec CAssn)
open scoped Pointwise ProdAlg

variable {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {N : sig.ThrDes} {T : ThrModel (interp A Fam) N} {Γ : Ctx sig}
    {app : Fam → Val A → T.Fml}
    {ha : ∀ (π : FinPerm A) (Q : Fam) (y : Val A), app (π • Q) (π • y) = π • app Q y}

private theorem rotate {W : Type} [SepAlg W] (P F Q : Set W) :
    star (star P F) Q ⊆ star P (star Q F) := by
  rintro z ⟨pf, q, ⟨p, f, hp, hf, j⟩, hq, k⟩
  obtain ⟨fq, i, k'⟩ := join_assoc j k
  exact ⟨p, fq, hp, ⟨q, f, hq, hf, join_comm i⟩, k'⟩

theorem alloc_exchange_iff (a : (allocAtSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .allocAt)) (e : Tm sig .pure Γ .unit)
    (F : CAssn T Γ) (B : CAssn T (trg .allocAt :: Γ)) :
    OpSpec.Exch a v e F B ↔ F.wk.Entails ((allocReserve a v).wk.star B) := by
  constructor
  · rintro h ⟨γ, x⟩ p hp
    exact h (γ, x) ⟨p, emp, hp, rfl, join_emp p⟩
  · rintro h ⟨γ, x⟩ p ⟨f, _, hf, rfl, j⟩
    rw [join_func j (join_emp f)]
    exact h (γ, x) hf

theorem unshare_exchange_iff (a : (unshareSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .unshare)) (e : Tm sig .pure Γ .unit)
    (F : CAssn T Γ) (B : CAssn T (trg .unshare :: Γ)) :
    OpSpec.Exch a v e F B ↔ (F.wk.star (OpSpec.takeAt a v e)).Entails B := by
  constructor
  · intro h γ p hp
    obtain ⟨_, f, rfl, hf, j⟩ := h γ hp
    rw [join_func j (join_comm (join_emp f))]
    exact hf
  · intro h γ p hp
    exact ⟨emp, p, rfl, h γ hp, join_comm (join_emp p)⟩

theorem alloc_reserved (a : (allocAtSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .allocAt)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    OpSpec.Exch a v e ((allocReserve a v).star F) F.wk :=
  (alloc_exchange_iff ..).2 fun _ => subset_rfl

theorem unshare_recover (a : (unshareSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .unshare)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    OpSpec.Exch a v e F ((OpSpec.takeAt a v e).star F.wk) :=
  (unshare_exchange_iff ..).2 fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩

theorem xchg_reserved (a : (xchgSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .xchg)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    OpSpec.Exch a v e ((xchgReserve a v).star F) ((OpSpec.takeAt a v e).star F.wk) :=
  fun _ => rotate _ _ _

theorem cas_reserved (a : (casSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .cas)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ) :
    Transfer a v e ((hit (OpSpec.putAt a v e)).star F) ((hit (OpSpec.takeAt a v e)).star F) :=
  fun _ => rotate _ _ _

theorem cas_preserve (a : (casSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .cas)) (e : Tm sig .pure Γ .unit) (F : CAssn T Γ)
    (h : ∀ γ, T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.1) ⊆
      T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.2)) :
    Transfer a v e F F :=
  fun γ _ ⟨p, q, hp, ⟨hq, o⟩, j⟩ => ⟨q, p, ⟨h γ hq, o⟩, hp, join_comm j⟩

theorem cas_empty_iff (a : (casSpec T app ha).AnnIn Γ)
    (v : Tm sig .pure Γ (src .cas)) (e : Tm sig .pure Γ .unit) :
    Transfer a v e .emp .emp ↔ ∀ γ, T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.1) ⊆
      T.sem (app (a.at γ).fam ((interp A Fam).val v γ).2.2) := by
  constructor
  · intro h γ p hp
    let q : LPart A (StW A Fam) T.Fml := (p, Obs.none)
    obtain ⟨u, _, hu, rfl, j⟩ := h γ (show q ∈ _ from
      ⟨emp, q, rfl, ⟨hp, rfl⟩, join_comm (join_emp q)⟩)
    rw [← join_func j (join_emp u)] at hu
    exact hu.1
  · exact cas_preserve a v e .emp

end SSA.CASStage.Proofs
