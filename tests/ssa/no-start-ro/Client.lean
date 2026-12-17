module

import Silmaril.SSA.NoStartRO.Thms

/-! Compare both sides of Neel Krishnaswami's decision 78 on a
standard-heap region, then change just the exit contract. -/

namespace SSA.NoStartRO.Client

open Example Designated Designated.Ref Designated.SC Designated.SC.Std Nom Pool SepAlg
open scoped ProdAlg

abbrev T := thr ℕ

/-- At the same name, the left tag admits an impossible holding
and the right tag admits one with a start. Both satisfy the invariant. -/
theorem twoInputs (D : Finset ℕ) :
    before 7 ∈ inputs.sat (left (7 : ℕ)) ∧ ¬ HasStart (model ℕ).sig Unit T.sem D (before 7).1 ∧
    after 7 ∈ inputs.sat (right (7 : ℕ)) ∧ HasStart (model ℕ).sig Unit T.sem D (after 7).1 := by
  exact ⟨mem_inputs.mpr ((mem_left _).mpr rfl), no_start 7 D,
    mem_inputs.mpr ((mem_right _).mpr rfl), fits 7 D⟩

theorem sameProgram :
    (scTot T).ValidReg out program pre ∧ V4b3f8f5b.SC.CEffRegR (out (A := ℕ)) program pre Fx.one ∧
    (scRuns T).ValidReg strengthened program inputs ∧
    ¬ (SSA.Ref.scTotCl T).ValidReg strengthened program inputs :=
  ⟨thread_total, effect, partial_valid, invalid program⟩

/-- With an arbitrary lockset-free exit satisfying the original contract,
the missing condition is exactly the test at the left tag. -/
theorem leftTest (L : LTyR T.parts Γ K) (free : ∀ γ x, NoLockset (L.at γ x))
    (valid : (SSA.Ref.scTotCl T).ValidReg L program pre) (φ : Fx) :
    (∀ F : CAssn T Γ, (SSA.Ref.scTotCl T).ValidReg (((L.and pre).star F).seq φ)
      program ((pre.and pre).star F)) ↔ ∀ a : ℕ, before a ∈ L.at (left a) () := by
  have test := strengthen_iff (J := pre) Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16
    SSA.Std.localActD16 free valid (fun γ q h D env part => (effect .ro trivial γ q h D env part).2)
    (by
      rintro ⟨⟨⟨⟩, a⟩, ⟨⟩ | ⟨⟩⟩ q u h k _
      · exact ((mem_left a).mp h).trans ((mem_left a).mp k).symm
      · exact ((mem_right a).mp h).trans ((mem_right a).mp k).symm)
    (by
      rintro ⟨⟨⟨⟩, a⟩, ⟨⟩ | ⟨⟩⟩ q h _ unfit
      · obtain rfl := (mem_left a).mp h
        exact ⟨reserved_cell (.inr ⟨⟨.emp, 0⟩, rfl, rfl⟩), 0, ∅, .inl rfl,
          fun _ lt => not_lt_of_ge zero_le lt.1⟩
      · obtain rfl := (mem_right a).mp h
        exact (unfit (fits a ∅)).elim) φ
  rw [test]
  constructor
  · intro returns a
    have mem := (mem_left a).mpr rfl
    obtain ⟨⟨⟩, post⟩ := returns (left a) (before a) mem mem (no_start a ∅)
    exact post
  · rintro h ⟨⟨⟨⟩, a⟩, ⟨⟩ | ⟨⟩⟩ q e _ unfit
    · exact ⟨(), ((mem_left a).mp e).symm ▸ h a⟩
    · obtain rfl := (mem_right a).mp e
      exact (unfit (fits a ∅)).elim

/-- Keep the program, precondition and impossible starts. Accept the
unchanged entry in addition to the result of destruction. -/
noncomputable def relaxed : LTyR T.parts Γ K := .arr .unit (result.assn.or pre).wk Fx.one

theorem repaired (φ : Fx) (F : CAssn T Γ) :
    (SSA.Ref.scTotCl T).ValidReg (((relaxed.and pre).star F).seq φ) program ((pre.and pre).star F) := by
  have free : ∀ γ x, NoLockset (relaxed.at γ x) :=
    fun γ _ => (CAssn.LocksetFree.or (CAssn.LocksetFree.assn result) pre_free) γ
  have valid : (scTot T).ValidReg relaxed program pre := fun γ q h D env part =>
    scTot_cons (fun _ _ mem => Or.inl mem) (thread_total γ q h D env part)
  exact (leftTest relaxed free (fun γ => SSA.Ref.scTot_validAt_cl (valid γ)) φ).mpr
    (fun a => .inr ((mem_left a).mpr rfl)) F

/-- In contrast, a formula demanding both whole cells at once is empty. -/
def impossible : T.Fml := ⟨.star (inner 7).body (outer 7).body, 0⟩

theorem incompatible : T.sem impossible = ∅ := by
  let _ : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨u, v, rfl, rfl, j⟩
  have e := (cell_full_sub (Sub.of_join_left j)).symm.trans (cell_full_sub (Sub.of_join_right j))
  cases congrArg (fun c : LCell (SSA.Std.Fml ℕ) => c.fml.body) (Option.some.inj e)

/-- Even bottom admits the empty exit here via the impossible destroy. -/
theorem emptyFormula (D : Finset ℕ) :
    SSA.SC.Pool.TotCl (model ℕ).Mt T.sem T.lvl (fun _ _ => ∅) (fun _ _ => ∅)
      D (⊥ : T.Tr Unit) (cell (Heap ℕ) 7 (LCell.full false impossible)) 0 ∅ := by
  let _ : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
  exact (impossible_destroy (join_comm (join_emp _))
    (by rw [incompatible]; exact fun _ h => h.elim) (fun π _ => Tree.smul_bot π)).2

end SSA.NoStartRO.Client
