module

public import Silmaril.SSA.StagePrefix.Move.Thms

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {R : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

namespace Proofs

variable {ok : (Env.lazyOf M sem E G R F).Q → Prop} {u v : Point S E A}
  (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y)

/-- Every finite prefix projects without collection, for any continuation. -/
theorem reach (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u v) :
    AtStart v ∧ (before M sem (goOn M sem E F d)).Reach (beside u) (beside v) := by
  induction h with
  | refl => exact ⟨start, .refl _⟩
  | tail _ tr ih =>
    rcases tr with st | ⟨acc, mv⟩
    · obtain ⟨s, t⟩ := step d ih.1 st
      exact ⟨s, ih.2.tail (.inl t)⟩
    · obtain ⟨s, m⟩ := move d ih.1 mv
      exact ⟨s, ih.2.tail (.inr ⟨acc, m⟩)⟩

/-- The infinite branch of `first_inf` projects with infinitely many
marked moves and no collection, even for an arbitrary continuation. -/
theorem inf (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Inf u) :
    (before M sem (goOn M sem E F d)).Inf (beside u) := by
  apply Sys.inf_of (R := fun a b => AtStart a ∧ b = beside a) _ _ ⟨start, rfl⟩ h
  · rintro a _ a' ⟨s, rfl⟩ hr
    obtain ⟨s', path⟩ := reach d s hr
    exact ⟨_, path, s', rfl⟩
  · rintro a _ a' ⟨s, rfl⟩ hm
    obtain ⟨s', m⟩ := move d s hm
    exact ⟨_, _, .refl _, m, s', rfl⟩

/-- The witness to setting the flag lies strictly inside the pre-collection
system, so its mark also transfers under `move`. -/
theorem marked
    (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u v)
    (shut : u.2.2.2 = false) (set : v.2.2.2 = true) :
    ∃ a b, (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u a ∧
      (before M sem ((Env.lazyOf M sem E G R F).gate ok)).move a true b ∧
      (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach b v := by
  induction h with
  | refl => rw [shut] at set; cases set
  | @tail a b pre tr ih =>
    by_cases ha : a.2.2.2 = true
    · obtain ⟨x, y, hx, m, hy⟩ := ih ha
      exact ⟨x, y, hx, m, hy.tail tr⟩
    rcases tr with st | ⟨acc, m⟩
    · exact (ha ((gate_step_flag st).symm.trans set)).elim
    have flag := gate_move_flag m.1
    cases acc with
    | true => exact ⟨a, b, pre, m, .refl _⟩
    | false => exact (ha (by simpa [flag] using set)).elim

end Proofs

end SSA.Pool.StagePrefix
