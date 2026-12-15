module

public import Silmaril.Calculi.SSABridge.Labels.Defs
public import Silmaril.Calculi.SSABridge.Equations.Thms
public import Silmaril.SSA.Krishnaswami.Trans.DEqv.Thms

/-! Convert left-nested λ_lab tags into the native right-nested sum. -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs

open Isotope Isotope.LetIter.LocallyNameless Isotope.LetIter.Semantics
open Isotope.Morphism.SSAIter
open Isotope.SSA.FiniteSum (sumTy)

universe u v

variable {S : SSA.Sig} {Γ Δ K : SSA.Ctx S} {P : S.CTy}
  {n m : Nat} {Φ : Type}

theorem repack_typed (K : SSA.Ctx S) (β : BoundCtx (Ty S.Base) n) :
    HasType (Op S) .nil (β.snoc (typeCode (SSA.lty K).erase)) (repack K.length n)
      (sumTy (context K).get) := by
  induction K generalizing n with
  | nil => exact .bv
  | cons A K ih =>
    exact .case .bv (.inr (ih _)) (.inl .bv)

theorem repack_subst (k : Nat) (σ : Fin n → Tm Empty Φ m) :
    (repack k n).bsubst (Tm.upSub σ) = repack k m := by
  induction k generalizing m n with
  | zero => rfl
  | succ k ih =>
    simp only [repack, Tm.bsubst, ih]
    rfl

private theorem list_slots (K : SSA.Ctx S) :
    List.ofFn (context K).get = (context K).toList := by
  induction K with
  | nil => rfl
  | cons A K ih =>
    rw [List.ofFn_succ]
    exact congrArg (List.cons (typeCode A)) ih

theorem recordRegion_typed (t : SSA.LTm S Γ (SSA.lty K) P) :
    (recordRegion t).HasType (context (P.ext Γ)).toList (context K).toList := by
  rw [← list_slots K]
  exact decode_hasType (.let₁ (toIter_typed t.D) (repack_typed K (context (P.ext Γ))))

variable {α : Type u} {σ : Type v} {instr : Φ → Value α → σ → Value α → σ → Prop}
  {s s' : σ} {out : Value α}

private theorem bv_value {bound : BoundEnv α n} {i : Fin n}
    (h : Eval instr Empty.elim bound (.bv i) s out s') :
    bound i = out ∧ s = s' := by cases h; exact ⟨rfl, rfl⟩

theorem repack_eval_iff {k : Nat} (i : Fin k) (bound : BoundEnv α (n + 1)) :
    Eval instr Empty.elim bound (repack k n) s (tagValue i out) s' ↔
      bound 0 = recordTag i.val out ∧ s = s' := by
  induction k generalizing n s with
  | zero => exact i.elim0
  | succ k ih =>
    induction i using Fin.cases with
    | zero =>
      constructor
      · intro h
        cases h with
        | case_inl _ b => cases b
        | case_inr a b =>
          cases b with
          | inl v =>
            obtain ⟨hv, rfl⟩ := bv_value v
            simp only [extend_zero] at hv
            rw [hv] at a
            exact bv_value a
      · rintro ⟨h, rfl⟩
        change bound 0 = .inr out at h
        exact .case_inr (h ▸ .bv) (.inl .bv)
    | succ j =>
      constructor
      · intro h
        cases h with
        | case_inr _ b => cases b
        | case_inl a b =>
          cases b with
          | inr v =>
            obtain ⟨hv, rfl⟩ := (ih j _).1 v
            simp only [extend_zero] at hv
            rw [hv] at a
            exact bv_value a
      · rintro ⟨h, rfl⟩
        change bound 0 = .inl (recordTag j.val out) at h
        exact .case_inl (h ▸ .bv) (.inr ((ih j _).2 ⟨rfl, rfl⟩))

theorem recordRegion_eval_iff (t : SSA.LTm S Γ (SSA.lty K) P)
    {instr : Op S → Value α → σ → Value α → σ → Prop}
    {env : LambdaSSA.Semantics.Env α} {bound : BoundEnv α (P.ext Γ).length}
    (h : Morphism.CaseSSA.EnvAgrees env bound) {label : Nat} :
    LambdaSSA.Semantics.Region.Eval instr env (recordRegion t) s label out s' ↔
      label < K.length ∧ Eval instr Empty.elim bound (labelCode t) s (recordTag label out) s' := by
  rw [recordRegion, decode_eval_iff (free := Empty.elim) h]
  constructor
  · rintro ⟨i, rfl, he⟩
    cases he with
    | let₁ arg body =>
      obtain ⟨hv, rfl⟩ := (repack_eval_iff i _).1 body
      simp only [extend_zero] at hv
      exact ⟨i.isLt, hv ▸ arg⟩
  · rintro ⟨hl, ev⟩
    exact ⟨⟨_, hl⟩, rfl, .let₁ ev ((repack_eval_iff _ _).2 ⟨rfl, rfl⟩)⟩

end Silmaril.Calculi.SSABridge.Proofs
