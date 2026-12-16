module

public import Silmaril.Proofs.SSA.BasePreservation.RootBeta.Arrow

/-! Invert a pair even when equality transferred effects to its components. -/

public section

namespace SSA.BasePreservation.RootBeta.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {Γ : Ctx sig}
  {A : sig.Ty} {l k k' : sig.LTy} {L : LTyR (model N) Γ l} {μ : Mode} {ε : Fx}

variable {M : LTyR (model N) Γ k} {K : LTyR (model N) Γ k'}
  {s : RTm (model N) Γ l (.lab k)} {t : RTm (model N) Γ l (.lab k')}

private def Pair (S : Specs (model N)) (m : Mode) (L : LTyR (model N) Γ l) :
    {k : sig.LTy} → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | _, .pair t u, .prod M K => D S (.lab m L t M) ∧ D S (.lab m L u K)
  | _, _, _ => True

private def Test (S : Specs (model N)) : Judg (model N) (HeapTypicality.effects N) → Prop
  | .lab m L t M => Pair S m L t M
  | _ => True

theorem part {t : RTm (model N) Γ l (.lab k)} (h : D S (.lab μ L t M)) : D S (.lab .part L t M) :=
  toMode_lab h (Mode.Below.part _)

private theorem split {j} (d : D S j) : Test S j := by
  induction d
  all_goals try exact trivial
  case pair h k _ _ => exact ⟨h, k⟩
  case subLab t _ h ih =>
    cases t <;> try exact trivial
    cases h with
    | prod a b => exact ⟨.subLab ih.1 a, .subLab ih.2 b⟩
  case narrowLab M t _ h ih =>
    cases t <;> try exact trivial
    cases M
    exact ⟨.narrowLab ih.1 h, .narrowLab ih.2 h⟩
  case meet M M' t _ _ ih ik =>
    cases t <;> try exact trivial
    cases M; cases M'
    exact ⟨.meet ih.1 ik.1, .meet ih.2 ik.2⟩
  case exLab M t _ ih =>
    cases t <;> try exact trivial
    cases M
    exact ⟨.exLab ih.1, .exLab ih.2⟩
  case frameLab M t _ F ih =>
    cases t <;> try exact trivial
    cases M
    exact ⟨.frameLab ih.1 F, .frameLab ih.2 F⟩
  case thenLab M t _ φ ih =>
    cases t <;> try exact trivial
    cases M
    exact ⟨.thenLab ih.1 φ, .thenLab ih.2 φ⟩
  case forgetLab M t _ ih =>
    cases t <;> try exact trivial
    cases M
    exact ⟨.forgetLab ih.1, .forgetLab ih.2⟩
  case eqEffectLab M₀ M t _ d he e f ih _ _ =>
    cases t <;> try exact trivial
    cases M₀; cases M
    have hd := part d
    have h := part (Der.eqEffectLab d he e f)
    simp only [LTyR.set] at he
    injection he with _ _ a b
    have left := Der.andBeta1 (.fst hd) (part ih.1)
    have right := Der.andBeta2 (.snd hd) (part ih.2)
    exact ⟨.eqEffectLab ih.1 a (.effEqLab (.symmLab left) rfl a) (.fst h),
      .eqEffectLab ih.2 b (.effEqLab (.symmLab right) rfl b) (.snd h)⟩

theorem pair_iff :
    D S (.lab μ L (.pair s t) (.prod M K)) ↔ D S (.lab μ L s M) ∧ D S (.lab μ L t K) :=
  ⟨fun h => split h, fun h => .pair h.1 h.2⟩

end SSA.BasePreservation.RootBeta.Proofs
