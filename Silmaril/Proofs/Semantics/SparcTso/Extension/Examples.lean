module

public import Silmaril.Semantics.SparcTso.Extension.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.EquivFin
import Silmaril.Proofs.Semantics.SparcTso.Extension.Basic

/-!
# SPARC TSO: witnesses for the corrections to Prop. 2.4

* `Prop24Infinite`: an infinite program order where the literal hypothesis of
  Prop. 2.4 holds ("`μ_a` does not exist", because the writes under `a` form an
  infinite ascending chain) but `<_ab` is TSO-consistent from no initial state.
* `Prop24Gap`: a three-event finite program order (a write that forks into two skips)
  where the strict hypothesis `μ_a <_T μ_b` holds in neither orientation of the only
  incomparable pair, while the corrected hypothesis `μ_a ≤_T μ_b` does.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Extension

open Silmaril.Semantics Silmaril.Semantics.SparcTso

namespace Prop24Infinite

open Silmaril.Semantics.SparcTso.Prop24Infinite

theorem programOrder : ProgramOrder pomset where
  po e := by cases e <;> trivial
  finiteHeight e := by
    have : IsEmpty (pomset.below e) := ⟨fun x => x.2⟩
    infer_instance

theorem tso : TsoConsistent pomset tlt σ where
  irrefl e := by cases e <;> simp [tlt]
  trans {x y z} := by
    cases x <;> cases y <;> cases z <;> simp [tlt]
    omega
  ordering := by
    intro w w' hw hw' hne
    rcases w with i | _ | _ | _ <;> rcases w' with j | _ | _ | _ <;>
      first | exact (hw : False).elim | exact (hw' : False).elim |
        exact Nat.lt_or_gt_of_ne fun h => hne (h ▸ rfl)
  value := by
    intro e x v hr
    cases e <;> simp at hr
    obtain ⟨-, rfl⟩ := hr
    refine Or.inr (Or.inr ⟨fun w hwx hw => ?_, fun w hwx hw => ?_, rfl⟩) <;>
      cases w <;> first | exact (hwx : False).elim | simp_all [TLe, tlt, Pomset.le]
  loadOp _ _ _ h := h.elim
  storeStore _ _ _ _ h := h.elim
  fork _ _ _ h _ _ := h.elim
  join _ _ _ h _ _ := h.elim

theorem incomparable : TIncomparable pomset tlt .a .b := by
  simp [TIncomparable, TLe, tlt]

theorem hyp : Prop24Hyp pomset tlt .a .b := by
  refine Or.inr ?_
  rintro ⟨m, hm, -, hmax⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = .w n := by
    cases m <;> first | exact ⟨_, rfl⟩ | exact (hm : False).elim
  rcases hmax (.w (n + 1)) trivial (Or.inr trivial) with h | h
  · cases h
  · exact absurd h (by simp [tlt])

theorem not_tso_extend (σ' : Unit → Option ℕ) :
    ¬ TsoConsistent pomset (extend pomset tlt .a .b) σ' := by
  intro h
  rcases h.value .r () 0 rfl with ⟨w, hwl, -, hmax, -⟩ | ⟨w, hwl, hle, -, -⟩ | ⟨hT, -, -⟩
  · rcases w with n | _ | _ | _ <;> cases hwl
    exact hmax (.w (n + 1)) rfl (Or.inr (Or.inr ⟨Or.inr trivial, Or.inr trivial⟩))
      (Or.inl (Nat.lt_succ_self n))
  · rcases hle with rfl | h
    · cases hwl
    · exact h.elim
  · exact hT (.w 0) rfl (Or.inr (Or.inr ⟨Or.inr trivial, Or.inr trivial⟩))

end Prop24Infinite

namespace Prop24Strict

open Silmaril.Semantics.SparcTso.Prop24Strict

theorem programOrder : ProgramOrder pomset where
  po e := by fin_cases e <;> trivial
  finiteHeight _ := Subtype.finite (α := Fin 2)

theorem tso : TsoConsistent pomset pomset.lt (fun _ => some 0) where
  irrefl := pomset.lt_irrefl
  trans := pomset.lt_trans
  ordering := by unfold AxO; decide
  value := by
    intro r x v h
    fin_cases r <;> simp at h
    obtain ⟨-, rfl⟩ := h
    cases x
    refine Or.inr (Or.inr ⟨?_, ?_, rfl⟩)
    · unfold TLe; decide
    · unfold Pomset.le; decide
  loadOp _ _ _ h := h.elim
  storeStore _ _ _ _ h := h.elim
  fork _ _ _ h _ _ := h.elim
  join _ _ _ h _ _ := h.elim

theorem incomparable : TIncomparable pomset pomset.lt 0 1 := by
  unfold TIncomparable TLe; decide

theorem not_hyp : ¬ Prop24Hyp pomset pomset.lt 0 1 := by
  rintro (⟨-, mb, -, ⟨hmb, hmb1, -⟩, -⟩ | hnone)
  · revert mb; unfold TLe; decide
  · exact hnone ⟨0, trivial, Or.inl rfl, by unfold TLe; decide⟩

theorem not_tso_extend (σ' : Unit → Option ℕ) :
    ¬ TsoConsistent pomset (extend pomset pomset.lt 0 1) σ' := by
  intro h
  rcases h.value 1 () 0 rfl with ⟨w, hwl, -⟩ | ⟨w, hwl, hle, -⟩ | ⟨hT, -, -⟩
  · fin_cases w <;> simp at hwl
  · rcases hle with rfl | h
    · simp at hwl
    · exact h.elim
  · exact hT 0 rfl (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))

end Prop24Strict

namespace Prop24Gap

open Silmaril.Semantics.SparcTso.Prop24Gap

theorem programOrder : ProgramOrder pomset where
  po e := by fin_cases e <;> trivial
  finiteHeight _ := Subtype.finite (α := Fin 3)

theorem tso (σ : Unit → Option ℕ) : TsoConsistent pomset pomset.lt σ where
  irrefl := pomset.lt_irrefl
  trans := pomset.lt_trans
  ordering := by unfold AxO; decide
  value := by
    intro r x v h
    fin_cases r <;> simp at h
  loadOp := by unfold AxL; decide
  storeStore := by unfold AxS; decide
  fork := by unfold AxF Pomset.Incomparable Pomset.le; decide
  join := by unfold AxJ Pomset.Incomparable Pomset.le; decide

theorem incomparable : TIncomparable pomset pomset.lt 1 2 := by
  unfold TIncomparable TLe; decide

theorem only_pair : ∀ x y : Fin 3, x ≠ y → ¬ pomset.lt x y → ¬ pomset.lt y x →
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  decide

/-- The maximum write under either skip is the forking write `0`. -/
theorem isMaxWriteBelow_iff (x : Fin 3) (hx : x ≠ 0) (m : Fin 3) :
    IsMaxWriteBelow pomset pomset.lt x m ↔ m = 0 := by
  revert x m; unfold IsMaxWriteBelow TLe; decide

theorem not_hyp_of_ne (x y : Fin 3) (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ Prop24Hyp pomset pomset.lt x y := by
  rintro (⟨ma, mb, ha, hb, hlt⟩ | hnone)
  · rw [isMaxWriteBelow_iff x hx] at ha
    rw [isMaxWriteBelow_iff y hy] at hb
    subst ha hb
    exact pomset.lt_irrefl _ hlt
  · exact hnone ⟨0, (isMaxWriteBelow_iff x hx 0).2 rfl⟩

theorem not_hyp : ¬ Prop24Hyp pomset pomset.lt 1 2 ∧ ¬ Prop24Hyp pomset pomset.lt 2 1 :=
  ⟨not_hyp_of_ne 1 2 (by decide) (by decide), not_hyp_of_ne 2 1 (by decide) (by decide)⟩

theorem hypLe : Prop24HypLe pomset pomset.lt 1 2 :=
  Or.inl ⟨0, 0, (isMaxWriteBelow_iff 1 (by decide) 0).2 rfl,
    (isMaxWriteBelow_iff 2 (by decide) 0).2 rfl, Or.inl rfl⟩

theorem tso_extend (σ : Unit → Option ℕ) :
    TsoConsistent pomset (extend pomset pomset.lt 1 2) σ :=
  prop_2_4 (tso σ) incomparable hypLe

end Prop24Gap

end Silmaril.Proofs.Semantics.SparcTso.Extension
