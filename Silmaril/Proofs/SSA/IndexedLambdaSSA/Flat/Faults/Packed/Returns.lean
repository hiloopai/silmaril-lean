module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Paths
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Steps

/-! # Finite execution with arbitrary captures through the singleton dispatcher -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Region (Eval Follow)
open LambdaSSA.Region (packedExitValue)

universe u v w z
variable {Φ : Type v} {α : Type w} {σ : Type z} {b B e n j : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env : Env α} {s m t : σ}
  {r : LambdaSSA.Region Φ} {rs : Fin b → LambdaSSA.Region Φ} {a : Value α} {x : Point α σ}

private theorem advance {i : Nat} (hi : i < b) (jump : JumpAt instr env r rs s x i a t) :
    Next instr env r rs s x (.block i a t) := by
  cases x with
  | entry => exact ⟨hi, jump⟩
  | block => obtain ⟨h, jump⟩ := jump; exact ⟨h, hi, jump⟩

private theorem follow_exit {i : Nat} {v : Value α} (run : Follow instr env rs i v m j a t) :
    (∃ x, Reach (Next instr env r rs s) x ∧ JumpAt instr env r rs s x i v m) →
      ∃ x, Reach (Next instr env r rs s) x ∧ JumpAt instr env r rs s x (b + j) a t := by
  induction run using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | exit outside => rw [Nat.add_sub_of_le outside]; exact id
  | step hi head _ _ ih =>
    rintro ⟨x, hr, jump⟩
    exact ih ⟨_, hr.tail (advance hi jump), hi, head⟩
  | _ => trivial

private theorem finish (hr : Reach (Next instr env r rs s) x) {i : Nat} {v : Value α}
    (jump : JumpAt instr env r rs s x i v m) (rest : Follow instr env rs i v m j a t) :
    Eval instr env (.cfg r b rs) s j a t := by
  induction hr generalizing i v m with
  | refl => exact .cfg jump rest
  | @tail x y _ step ih =>
    cases y with
    | entry =>
      cases x with
      | entry => exact step.elim
      | block => obtain ⟨_, bad⟩ := step; exact bad.elim
    | block l v' m' =>
      obtain ⟨hi, body⟩ := jump
      apply ih (i := l) (v := v') (m := m') _ (.step hi body rest)
      cases x with
      | entry => exact step.2
      | block => obtain ⟨hi, _, head⟩ := step; exact ⟨hi, head⟩

theorem cfg_eval_iff :
    Eval instr env (.cfg r b rs) s j a t ↔
      ∃ x, Reach (Next instr env r rs s) x ∧ JumpAt instr env r rs s x (b + j) a t := by
  constructor
  · intro run
    cases run with | cfg head rest => exact follow_exit rest ⟨.entry, .refl, head⟩
  · rintro ⟨x, hr, jump⟩
    have tail := Follow.exit (instr := instr) (env := env) (blocks := rs)
      (value := a) (s := t) (Nat.le_add_right b j)
    exact finish hr jump (by simpa using tail)

variable {τ : Type u} [TypeFormers τ] [HasTy Φ τ] {p : Profile}
  {R : Fin B → τ} {D : Fin e → τ} {β : BoundCtx τ n}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

theorem eval_iff (d : Padding g h) (typed : h.HasType β R D) :
    Eval instr env (LambdaSSA.FiniteCFG.packedExecutionRegion typed) s j a t ↔
      ∃ i v, FiniteCFG.Eval instr env g s i v t ∧ j = 0 ∧ a = packedExitValue i.val v := by
  rw [execution_eq, cfg_eval_iff]
  constructor
  · rintro ⟨y, reached, last⟩
    obtain ⟨x, hr, rfl⟩ := (d.packed_reach_iff typed).mp reached
    have native := d.reach_iff.mpr hr
    obtain ⟨l, v, run, tag⟩ := (jump_iff typed (bounds d (reach_inBounds hr))).mp last
    by_cases inside : l < B
    · rw [Routed, ite_eq_left inside] at tag
      omega
    · rw [Routed, ite_eq_right inside] at tag
      have ret : Eval instr env h.erase s (l - B) v t := by
        rw [LambdaSSA.FiniteCFG.erase, cfg_eval_iff, native_next, Nat.add_sub_of_le (Nat.le_of_not_gt inside)]
        exact ⟨x, native, run⟩
      obtain ⟨i, hi, ret⟩ := d.eval_iff.mp ret
      exact ⟨i, v, ret, by omega, by rw [← hi]; exact tag.2⟩
  · rintro ⟨i, v, ret, rfl, rfl⟩
    have run := d.eval_iff.mpr ⟨i, rfl, ret⟩
    rw [LambdaSSA.FiniteCFG.erase, cfg_eval_iff, native_next] at run
    obtain ⟨x, reached, last⟩ := run
    have hr := d.reach_iff.mp reached
    refine ⟨encode x, (d.packed_reach_iff typed).mpr ⟨x, hr, rfl⟩, ?_⟩
    apply (jump_iff typed (bounds d (reach_inBounds hr))).mpr
    exact ⟨_, _, last, by simp [Routed, Nat.not_lt_of_ge (Nat.le_add_right B i.val)]⟩

theorem eval_at (d : Padding g h) (typed : h.HasType β R D) (i : Fin e) :
    Eval instr env (LambdaSSA.FiniteCFG.packedExecutionRegion typed) s 0 (packedExitValue i.val a) t ↔
      FiniteCFG.Eval instr env g s i a t := by
  rw [eval_iff d typed]
  constructor
  · rintro ⟨l, v, run, _, eq⟩
    have same := congrArg readTag eq
    simp only [readTag_pack, Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨hi, rfl⟩ := same
    exact Fin.ext hi ▸ run
  · exact fun run => ⟨i, a, run, rfl, rfl⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed
