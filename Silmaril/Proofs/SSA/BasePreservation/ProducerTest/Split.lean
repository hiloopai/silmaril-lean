module

public import Silmaril.SSA.BasePreservation.ProducerTest.Defs
public import Silmaril.SSA.BaseS7.Thms

/-! Combining and hiding interfaces for a partial producer and its caller. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Escape RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {t : RTm (model N) Γ l (.lab (.arr A))} {c v : RTm (model N) Γ (.arr A) .reg}
  {P Q : Assn (model N) Γ} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ (.arr A)}
  {m : Mode} {ε : Fx}

theorem allow (L : LTyR (model N) Γ l) : SubD (exits (model N) Γ l) L := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ _ => trivial) (Fx.one_le _)
  | prod _ _ a b => exact .prod a b

theorem allow_wk (B : sig.Ty) (l : sig.LTy) :
    (exits (model N) Γ l).wk (A := B) = exits (model N) (B :: Γ) l := by
  induction l with
  | top => rfl
  | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem loose {r : RTm (model N) Γ l .reg} (d : Proven (.reg m L r P ε)) :
    Proven (.reg .part L r P Fx.none) :=
  .subEffectReg (toMode_reg d (Mode.Below.part _)) (Fx.le_none _)

theorem separate (h : Proven (.lab m L t K)) (d : Proven (.reg m K c P ε)) : Split t c P := by
  have a := Der.narrowLab (toMode_lab h (Mode.Below.part _)) (allow L)
  have b : Proven (.reg .part (K.seq Fx.none) c P Fx.none) := loose (d.thenReg Fx.none)
  rw [Standard.seq_none] at b
  cases K
  exact ⟨_, a.subLab (SubD.set_none _), b⟩

theorem empty (t : RTm (model N) Γ l (.lab (.arr A))) (c : RTm (model N) Γ (.arr A) .reg) :
    Split t c .bot := by
  obtain ⟨K, d⟩ := BaseS7.unused (T := specs N) (m := .part) (L := exits (model N) Γ l) t
  exact separate (toDer d) .bot

theorem restrict (a : Split t c P) (h : Q.Entails P) : Split t c Q := by
  obtain ⟨U, d, b⟩ := a
  exact ⟨U, d, b.conseq h⟩

theorem extend (a : Split t c P) (F : Assn (model N) Γ) : Split t c (P.star F) := by
  obtain ⟨_, d, b⟩ := a
  exact separate (d.frameLab F) (b.frameReg F)

theorem both (a : Split t c P) (b : Split t v Q) :
    ∃ U : Assn (model N) (A :: Γ),
      Proven (.lab .part (exits (model N) Γ l) t (.arr A U .none)) ∧
      Proven (.reg .part (.arr A U .none) c P Fx.none) ∧
      Proven (.reg .part (.arr A U .none) v Q Fx.none) := by
  obtain ⟨U, dt, dc⟩ := a
  obtain ⟨V, et, ev⟩ := b
  exact ⟨U.or V, .subLab (.meet dt et) (.arr (fun _ _ h => h) (Fx.le_none _)),
    .narrowReg dc (.arr (fun _ _ h => .inl h) (Fx.le_refl _)),
    .narrowReg ev (.arr (fun _ _ h => .inr h) (Fx.le_refl _))⟩

theorem union (a : Split t c P) (b : Split t c Q) : Split t c (P.or Q) := by
  obtain ⟨U, d, x, y⟩ := both a b
  exact ⟨U, d, .or x y⟩

theorem project {b : RTm (model N) (B :: Γ) (.arr A) .reg} {R : Assn (model N) (B :: Γ)}
    (h : Split t.wk b R) :
    ∃ U : Assn (model N) (A :: Γ),
      Proven (.lab .part (exits (model N) Γ l) t (.arr A U .none)) ∧
      Proven (.reg .part (LTyR.arr A U .none).wk b R Fx.none) := by
  obtain ⟨U, dt, dc⟩ := h
  rw [← allow_wk] at dt
  refine ⟨_, .exLab dt, .narrowReg dc (.arr ?_ (Fx.le_refl _))⟩
  rintro ⟨⟨γ, z⟩, x⟩ w hw
  exact ⟨z, hw⟩

theorem hide {R : Assn (model N) (B :: Γ)} (h : Split t.wk c.wk R) : Split t c R.ex := by
  obtain ⟨U, dt, dc⟩ := project h
  exact ⟨U, dt, .exReg dc⟩

end SSA.BasePreservation.ProducerTest.Proofs
