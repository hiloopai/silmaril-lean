module

public import Silmaril.SSA.BasePreservation.StagedObservation.Defs

/-! Compare both spellings to the body at the witness of the observation
rule. This avoids weakening the body under a second observation binder. -/

public section

namespace SSA.BasePreservation.StagedObservation.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {Q : Assn (model N) (A :: Γ)} {F : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {r : RTm (model N) (A :: Γ) l .reg} {ε : Fx} {m : Mode}

local notation "E" => HeapTypicality.effects N

theorem atWitness {S : Specs (model N)} (e : Tm sig .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (d : Der S E (.reg m L.wk r (((Q.subst e).star F).wk.and (Assn.eqTop e)) ε)) :
    Der S E (.reg m L (bind Q r) ((Q.subst e).star F) (Fx.one.both ε)) ∧
      Der S E (.eqReg L (.observe A Q r) (bind Q r) ((Q.subst e).star F)) := by
  let R := (Q.subst e).star F
  let T := R.wk.and (Assn.eqTop e)
  let K := LTyR.arr A T ε
  have label : Der S E (.lab m L (.lam r) K) := .lam (𝓔 := E) d
  have jump : Der S E (.reg m K.wk (.app .stoup (.var .z)) T ε) := by
    refine .conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_
    rintro ⟨γ, a⟩ w h
    change w ∈ T.sat (γ, (model N).val (.var .z) (γ, a))
    rwa [Model.val_var]
  have relay := Der.observe (𝓔 := E) (ε := ε) e hf jump
  have direct := Der.observe (𝓔 := E) (ε := ε) e hf d
  have enabled : R.Entails (Coarse.enabled Q e) :=
    fun _ _ ⟨p, f, hp, _, j⟩ => ⟨p, f, hp, trivial, j⟩
  have call : Der S E (.reg m L (.app (.lam r) e) R ε) :=
    .conseq (.app label e (Fx.le_refl _)) (fun _ _ h => ⟨h, rfl⟩)
  have p := toMode_lab label (Mode.Below.part _)
  obtain ⟨body, k⟩ := RootBeta.ValueStep.contract (.arrow r e) (toMode_reg call (Mode.Below.part _))
  have u := Der.observeLaw e r hf enabled (toMode_reg direct (Mode.Below.part _)) body
  have a : Der S E (.reg .part K (.app .stoup e) R ε) :=
    .conseq (.app .stoup e (Fx.le_refl _)) (fun _ _ h => ⟨h, rfl⟩)
  have v := Der.observeLaw (𝓔 := E) (ε' := ε) e (.app .stoup (.var .z)) hf enabled
    (toMode_reg relay (Mode.Below.part _))
  simp only [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure] at v
  have t := Der.congSletReg p.reflLab (v a)
  have b := Der.stoupBetaReg (Der.sletReg p a) (toMode_reg call (Mode.Below.part _))
  exact ⟨.sletReg label relay, .transReg u (.symmReg (.transReg t (.transReg b k)))⟩

theorem reindex {i : sig.CTy} (b : Bool) (t : RTm (model N) Γ l i) (σ : Subst Γ Δ) :
    stage b (t.subst σ) = (stage b t).subst σ := by
  induction t generalizing Δ with
  | op f v r ih =>
    by_cases h : stop b f = true <;> simp only [RTm.subst, stage, h, Bool.false_eq_true, ↓reduceIte, ih]
  | @slet _ _ _ j x y _ ih => cases j <;> simp only [RTm.subst, stage, ih]
  | _ => simp only [stage, RTm.subst, bind, Tm.subst, Tm.up_pure, Subst.lift, *]

theorem weaken (b : Bool) (t : RTm (model N) Γ l .reg) (A : sig.Ty) :
    stage b (t.wk (A := A)) = (stage b t).wk := by
  rw [wk_eq_subst, wk_eq_subst, reindex]

end SSA.BasePreservation.StagedObservation.Proofs
