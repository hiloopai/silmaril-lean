module

public import Silmaril.SSA.BasePreservation.Abstraction.Defs

/-! Invert lambda typing at an arbitrary formal parameter. Exchanging
the parameter with an existential witness retains all names. -/

public section

namespace SSA.BasePreservation.Abstraction.Proofs
open Nom Ref SSA.Std Escape BaseStructure
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {S : Specs (model N)}
  {L : LTyR (model N) Γ l} {A B : sig.Ty} {m : Mode} {φ : Fx}

local notation "D" => Der S (HeapTypicality.effects N)

private theorem swap {P : Assn (model N) (A :: B :: Γ)} {r : RTm (model N) (A :: Γ) l .reg}
    (d : D (.reg m L.wk.wk (r.ren Ren.wk.lift) P Fx.none)) :
    D (.reg m L.wk.wk r.wk (P.ren Ren.swap) Fx.none) := by
  let σ := Subst.ofRen (Ren.swap : Ren (A :: B :: Γ) (B :: A :: Γ))
  have h := der_subst (heapSubst N) d σ (by
    rintro ⟨⟨γ, a⟩, b⟩
    change supp (𝔸 := N) ((model N).substEnv (Subst.ofRen Ren.swap) ((γ, a), b)) = supp ((γ, a), b)
    rw [Model.substEnv_ofRen, Model.renEnv_swap]
    simp only [supp_prod, Finset.union_assoc, Finset.union_comm (supp b) (supp a)])
  change D (.reg _ (L.wk.wk.substS σ) ((r.ren Ren.wk.lift).subst σ) (P.substS σ) Fx.none) at h
  have eq : (Ren.wk (Γ := Γ) (A := B)).lift.comp Ren.swap = (Ren.wk : Ren (A :: Γ) (B :: A :: Γ)) := by
    funext X x
    cases x <;> rfl
  unfold σ at h
  rw [Assn.substS_ofRen, LTyR.substS_ofRen, ← subst_ofRen, subst_subst, Subst.ofRen_comp, eq, ← wk_eq_subst] at h
  simp only [LTyR.wk_eq_ren, LTyR.ren_ren] at h ⊢
  exact h

private def Body (S : Specs (model N)) (m : Mode) (L : LTyR (model N) Γ l) :
    {k : sig.LTy} → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | _, .lam r, .arr _ P _ => Der S (HeapTypicality.effects N) (.reg m L.wk r P Fx.none)
  | _, _, _ => True

private def Bodies (S : Specs (model N)) : Site.J N → Prop
  | .lab m L t M => Body S m L t M
  | _ => True

private theorem bodies {z : Site.J N} (d : D z) : Bodies S z := by
  induction d
  all_goals try exact trivial
  case lam h _ => exact .subEffectReg h (Fx.le_none _)
  case subLab t _ sub ih =>
    cases t <;> try exact trivial
    cases sub with | arr hp _ => exact .conseq ih hp
  case narrowLab M t _ sub ih =>
    cases t <;> try exact trivial
    cases M
    exact .narrowReg ih sub.wk
  case meet M M' t _ _ ih ik =>
    cases t <;> try exact trivial
    cases M; cases M'
    exact .or ih ik
  case exLab M t _ ih =>
    cases t <;> try exact trivial
    cases M with
    | arr _ P _ =>
      refine .conseq (.exReg (swap ih)) ?_
      rintro ⟨γ, a⟩ w ⟨b, hb⟩
      refine ⟨b, ?_⟩
      change w ∈ P.sat ((model N).renEnv Ren.swap ((γ, a), b))
      rwa [Model.renEnv_swap]
  case frameLab M t _ F ih =>
    cases t <;> try exact trivial
    cases M
    have h := Der.frameReg ih F.wk
    rw [← LTyR.wk_star] at h
    exact h
  case thenLab M t _ δ ih =>
    cases t <;> try exact trivial
    cases M
    have h := Der.thenReg ih δ
    rw [← LTyR.seq_wk] at h
    exact .subEffectReg h (Fx.le_none _)
  case forgetLab M t _ ih =>
    cases t <;> try exact trivial
    cases M
    exact .forgetReg ih
  case eqEffectLab M₀ M t _ _ he _ _ ih _ _ =>
    cases t <;> try exact trivial
    cases M₀; cases M
    simp only [LTyR.set] at he
    injection he with _ e _
    cases e
    exact ih

theorem body {r : RTm (model N) (A :: Γ) l .reg} {P : Assn (model N) (A :: Γ)}
    (d : D (.lab m L (.lam r) (.arr A P φ))) : D (.reg m L.wk r P Fx.none) :=
  bodies d

end SSA.BasePreservation.Abstraction.Proofs
