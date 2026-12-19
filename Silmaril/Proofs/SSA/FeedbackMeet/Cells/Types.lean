module

public import Silmaril.SSA.FeedbackMeet.Cells.Defs
import Silmaril.SSA.ReturningRecords.Scheduler.Thms

/-! # Two valid simulations with opposite effect tests

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cells.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example ReturningRecords.Scheduler
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)

open SepAlg
variable {A B : Assn I [Loc]}

/-- Each step adds one zero cell beside the current owned heap. -/
theorem grow_type
    (ok : ∀ δ w, w ∈ A.sat δ → ∀ z u, Join (Heap.single z (.num 0)) w u → u ∈ B.sat δ) :
    D (.lab .tot (.arr Loc B .one) grow (.arr Loc A .detNb)) := by
  let K : LTyR I [] Slot := .arr Loc B .one
  let v : Tm sig .pure [Loc, Loc] Loc := .var (.s .z)
  have jump : D (.reg .tot K.wk.wk (.app .stoup v)
      ((((specs ℕ).sp .alloc).postAt (numT 0) .unit).star A.wk) Fx.one) := by
    refine .conseq (.app .stoup v (Fx.le_refl _)) ?_
    rintro ⟨δ, z⟩ _ ⟨f, w, hf, hw, j⟩
    change f = Heap.single z ((model ℕ).val (numT 0) δ) at hf
    rw [val_numT] at hf
    subst f
    change _ ∈ B.sat (δ.1, (model ℕ).val (.var (.s .z) : Tm sig .pure [Loc, Loc] Loc) (δ, z))
    rw [SSA.Std.val_var_s, SSA.Std.val_var_z]
    exact ok δ w hw z _ j
  have d := Der.op (Sg := specs ℕ) (𝓔 := effects ℕ) (F := A) (ε := Fx.one) (f := .alloc) (numT 0) .unit jump
  have g := d.conseq (P' := A) (fun _ w hw => ⟨_, w, rfl, hw, join_comm (join_emp w)⟩)
  exact .lam (ε := Fx.detNb) (g.subEffectReg ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩)

theorem adds (A : Assn I [Loc]) :
    D (.lab .tot (.arr Loc (admits 0) .one) grow (.arr Loc A .detNb)) :=
  grow_type (fun _ w _ z _ j => ⟨_, w, ⟨z, rfl⟩, trivial, j⟩)

theorem stays (n : ℕ) :
    D (.lab .tot (.arr Loc (admits n) .one) grow (.arr Loc (admits n) .detNb)) := by
  apply grow_type
  rintro δ w ⟨p, f, hp, _, j⟩ z u k
  obtain ⟨a, _, l⟩ := join_assoc j (join_comm k)
  exact ⟨p, a, hp, trivial, l⟩

theorem coin : D (.lab .tot exits toss (.arr Bit .top .nbOnly)) := by
  exact Der.lam (𝓔 := effects ℕ) (ε := Fx.nbOnly) (total_region (Γ := [Bit]) false)

theorem unused (A : Assn I [Bit]) : D (.lab .tot (.arr Bit A .one) toss (.arr Bit .bot .one)) := by
  exact Der.lam (𝓔 := effects ℕ) (ε := Fx.one) .bot

private theorem nb : Fx.detNb.le Fx.nbOnly := ⟨False.elim, False.elim, id⟩

theorem grades₀ : Grades (specs ℕ) (effects ℕ) exits body body mediator first first
    .nbOnly .nbOnly .detNb := by
  have g : D (.lab .tot ((exits.prod first).set .one) body (first.set .nbOnly)) :=
    .pair (.pair (.sletLab (.fst (.fst (.snd .stoup))) ((stays 0).subLab (.arr (fun _ _ a => a) nb)))
      (.sletLab (.fst .stoup) coin)) (.subLab (.snd (.snd .stoup)) (.arr (fun _ _ a => a) (Fx.one_le _)))
  refine ⟨g.forgetLab, g.forgetLab, ?_, .inl trivial⟩
  exact .pair (.pair (.sletLab (.fst (.fst .stoup)) (stays 0))
    (.subLab (.snd (.fst .stoup)) (.arr (fun _ _ a => a) (Fx.one_le _))))
    (.sletLab (.snd .stoup) ((unused .bot).subLab (.arr (fun _ _ a => a) (Fx.one_le _))))

theorem grades₁ : Grades (specs ℕ) (effects ℕ) exits body body mediator second second
    .detNb .detNb .nbOnly := by
  have g : D (.lab .tot ((exits.prod second).set .one) body (second.set .detNb)) :=
    .pair (.pair (.sletLab (.fst (.fst (.snd .stoup))) (stays 1))
      (.sletLab (.fst .stoup) ((unused .top).subLab (.arr (fun _ _ a => a) (Fx.one_le _)))))
      (.subLab (.snd (.snd .stoup)) (.arr (fun _ _ a => a) (Fx.one_le _)))
  refine ⟨g.forgetLab, g.forgetLab, ?_, .inr ⟨trivial, trivial⟩⟩
  exact .pair (.pair (.sletLab (.fst (.fst .stoup)) ((stays 1).subLab (.arr (fun _ _ a => a) nb)))
    (.subLab (.snd (.fst .stoup)) (.arr (fun _ _ a => a) (Fx.one_le _))))
    (.sletLab (.snd .stoup) coin)

end SSA.FeedbackMeet.Cells.Proofs
