module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Paths

/-! # Finite native continuations with shifted exit labels -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env : Env α}
  {s t : σ} {z : Value α} {out : Nat}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

private theorem path_follow (d : Padding g h) {j : Fin (b + e)} {x : Value α} {i : Fin e}
    (path : FiniteCFG.Path instr env g j x s i z t) :
    LambdaSSA.Semantics.Region.Follow instr env (fun k => (h.block k).erase)
      (relocate d.le j).val x s i.val z t := by
  induction path with
  | exit i x s =>
    rw [relocate_exit]
    have exit := LambdaSSA.Semantics.Region.Follow.exit (instr := instr) (env := env)
      (blocks := fun k => (h.block k).erase) (value := x) (s := s) (Nat.le_add_right B i.val)
    simpa using exit
  | step k step _ ih =>
    rw [relocate_block]
    refine .step (k.castLE d.le).isLt ?_ ih
    change LambdaSSA.Semantics.Region.Eval instr _ (h.block (k.castLE d.le)).erase _ _ _ _
    rw [d.block]
    exact (Flat.step_iff _ _ _).mpr ⟨_, rfl, step⟩

private theorem follow_path {blocks : Fin B → LambdaSSA.Region Φ} {first : Nat} {x : Value α}
    (run : LambdaSSA.Semantics.Region.Follow instr env blocks first x s out z t) :
    ∀ (h : LambdaSSA.FiniteCFG Φ B e n) (d : Padding g h),
      blocks = (fun k => (h.block k).erase) →
      ∀ (j : Fin (b + e)), first = (relocate d.le j).val →
        ∃ i, out = i.val ∧ FiniteCFG.Path instr env g j x s i z t := by
  induction run using LambdaSSA.Semantics.Region.Follow.rec
      (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | @exit env B label blocks x s outside =>
    intro h d _ j
    refine Fin.addCases (fun k => ?_) (fun i => ?_) j
    · rw [relocate_block]
      exact fun eq => (Nat.not_lt_of_ge outside (eq.symm ▸ (k.castLE d.le).isLt)).elim
    · rw [relocate_exit]
      rintro rfl
      exact ⟨i, by simp, .exit i x s⟩
  | @step env B label next out blocks x y z s m t inside jump _ _ ih =>
    intro h d hb j
    refine Fin.addCases (fun k => ?_) (fun i => ?_) j
    · rw [relocate_block]
      rintro rfl
      rw [hb] at jump
      change LambdaSSA.Semantics.Region.Eval instr _ (h.block (k.castLE d.le)).erase _ _ _ _ at jump
      rw [d.block] at jump
      obtain ⟨l, hl, step⟩ := (Flat.step_iff _ _ _).mp jump
      obtain ⟨i, hi, rest⟩ := ih h d hb l hl
      exact ⟨i, hi, .step k step rest⟩
    · rw [relocate_exit]
      rintro rfl
      exact (Nat.not_lt_of_ge (Nat.le_add_right B i.val) inside).elim
  | _ => trivial

theorem eval_iff (d : Padding g h) :
    LambdaSSA.Semantics.Region.Eval instr env h.erase s out z t ↔
      ∃ i, out = i.val ∧ FiniteCFG.Eval instr env g s i z t := by
  constructor
  · intro run
    cases run with
    | cfg entry follow =>
      rw [d.entry] at entry
      obtain ⟨j, hj, start⟩ := (Flat.step_iff _ _ _).mp entry
      obtain ⟨i, hi, path⟩ := follow_path follow h d rfl j hj
      exact ⟨i, hi, j, _, _, start, path⟩
  · rintro ⟨i, rfl, j, x, m, start, path⟩
    refine .cfg ?_ (path_follow d path)
    rw [d.entry]
    exact (Flat.step_iff _ _ _).mpr ⟨j, rfl, start⟩

theorem no_blocks_external_iff {g : FiniteCFG p Φ 0 e n} (d : Padding g h)
    {prim : Φ → Value α → σ → Prop} :
    LambdaSSA.Semantics.External.Diverges instr prim (.region env h.erase s) ↔
      LocalDivergence instr prim env g.entry s := by
  rw [d.external_iff, or_iff_right (no_blocks g)]
  constructor
  · rintro ⟨x, _, hp⟩
    cases x with
    | entry => exact hp
    | block => obtain ⟨hi, _⟩ := hp; exact (Nat.not_lt_zero _ hi).elim
  · exact fun hp => ⟨.entry, .refl, hp⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite
