module

public import Silmaril.SSA.HeapObservationCongruence.Defs

/-! Adapt the staging induction to Neel Krishnaswami's heap equations.
The observation and its relay both reduce at the typing witness. At
allocation the two tails need agree only on fresh replies. -/

public section
namespace SSA.HeapObservationCongruence.Proofs
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence StagedObservation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {ε : Fx} {m : Mode}

local notation "E" => HeapTypicality.effects N

private theorem witness {A : sig.Ty} {Q : Assn (model N) (A :: Γ)} {t : RTm (model N) (A :: Γ) l .reg}
    (e : Tm sig .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (d : WithHeap (.reg m L.wk t (((Q.subst e).star P).wk.and (Assn.eqTop e)) ε)) :
    WithHeap (.reg m L (bind Q t) ((Q.subst e).star P) (Fx.one.both ε)) ∧
      WithHeap (.eqReg L (.observe A Q t) (bind Q t) ((Q.subst e).star P)) := by
  let R := (Q.subst e).star P
  let T := R.wk.and (Assn.eqTop e)
  let K := LTyR.arr A T ε
  have label : WithHeap (.lab m L (.lam t) K) := .lam (𝓔 := E) d
  have jump : WithHeap (.reg m K.wk (.app .stoup (.var .z)) T ε) := by
    refine .conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_
    rintro ⟨γ, a⟩ w h
    change w ∈ T.sat (γ, (model N).val (.var .z) (γ, a))
    rwa [Model.val_var]
  have relay := Der.observe (𝓔 := E) (ε := ε) e hf jump
  have direct := Der.observe (𝓔 := E) (ε := ε) e hf d
  have enabled : R.Entails ((Q.subst e).star .top) := fun _ _ ⟨p, f, hp, _, j⟩ => ⟨p, f, hp, trivial, j⟩
  have atValue : R.Entails (T.subst e) := fun _ _ h => ⟨h, rfl⟩
  have h := toMode_lab label (Mode.Below.part _)
  have a : WithHeap (.reg .part K (.app .stoup e) R ε) := .conseq (.app .stoup e (Fx.le_refl _)) atValue
  have call : WithHeap (.reg .part L (.app (.lam t) e) R ε) := .conseq (.app h e (Fx.le_refl _)) atValue
  obtain ⟨body, beta⟩ := RootBeta.ValueStep.contract (.arrow t e) call
  have u := Der.observeLaw e t hf enabled (toMode_reg direct (Mode.Below.part _)) body
  have v : WithHeap (.eqReg K (.observe A Q (.app .stoup (.var .z))) (.app .stoup e) R) := by
    have x := Der.observeLaw (𝓔 := E) (ε' := ε) e (.app .stoup (.var .z)) hf enabled
      (toMode_reg relay (Mode.Below.part _))
    simp only [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure] at x
    exact x a
  have b := Der.stoupBetaReg (.sletReg h a) call
  exact ⟨.sletReg label relay, u.transReg ((h.reflLab.congSletReg v).transReg (b.transReg beta)).symmReg⟩

private theorem stage_wk (t : RTm (model N) Γ l .reg) (A : sig.Ty) :
    stage true (t.wk (A := A)) = (stage true t).wk := by
  rw [wk_eq_subst, wk_eq_subst, stage_subst]

private def Result : Site.J N → Prop
  | .reg m L t P ε => WithHeap (.reg m L (stage true t) P ε) ∧ WithHeap (.eqReg L t (stage true t) P)
  | _ => True

private theorem unchanged (d : WithHeap (.reg m L r P ε)) (eq : stage true r = r) :
    Result (.reg m L r P ε) := by
  simp only [Result, eq]
  exact ⟨d, .reflReg (toMode_reg d (Mode.Below.part _))⟩

private theorem replay {j : Site.J N} (d : WithHeap j) : Result j := by
  induction d with
  | observe e hf _ h =>
    obtain ⟨t, eq⟩ := witness e hf h.1
    exact ⟨t, .transReg (.congObserve e hf h.2) eq⟩
  | @op _ _ _ _ f v e _ _ _ _ h =>
    have cross : stop true f = false := by cases f <;> rfl
    simp only [Result, stage, cross, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.op v e h.1, .congOp e (fun _ => rfl) h.2⟩
  | opFresh v e hf _ h =>
    cases hf
    refine ⟨.opFresh v e rfl h.1, ?_⟩
    have eq := heap_fresh (v := v) h.2
    change WithHeap (.eqReg _ _ _ ((((specs N).sp .alloc).preAt v .unit).star _))
    rwa [alloc_preAt, emp_star]
  | sletReg t _ _ h =>
    exact ⟨.sletReg t h.1, .congSletReg (.reflLab (toMode_lab t (Mode.Below.part _))) h.2⟩
  | app t v e _ => exact unchanged (.app t v e) rfl
  | abort v => exact unchanged (.abort v) rfl
  | par x y f g r _ _ _ => exact unchanged (.par x y f g r) rfl
  | let_ _ h => exact ⟨.let_ h.1, .congLet (fun _ => rfl) h.2⟩
  | letpair _ h => exact ⟨.letpair h.1, .congLetpair (fun _ => rfl) h.2⟩
  | case _ _ h k => exact ⟨.case h.1 k.1, .congCase (fun _ => rfl) h.2 k.2⟩
  | inhale _ h => exact ⟨.inhale h.1, .congInhale h.2⟩
  | inhaleTotal a _ h => exact ⟨.inhaleTotal a h.1, .congInhale h.2⟩
  | exhale e a _ h => exact ⟨.exhale e a h.1, .congExhale e a h.2⟩
  | new _ h => exact ⟨.new h.1, .congNew h.2⟩
  | newInhaleTotal a _ h =>
    refine ⟨.newInhaleTotal a h.1, .congNew (.congInhale (.conseqEq h.2 ?_))⟩
    exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
  | refillTotal e a c _ h =>
    refine ⟨.refillTotal e a c h.1, .congExhale e a (.congInhale (.conseqEq h.2 ?_))⟩
    exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
  | bot => exact ⟨.bot, .botEq _ _⟩
  | conseq _ a h => exact ⟨.conseq h.1 a, .conseqEq h.2 a⟩
  | narrowReg _ a h => exact ⟨.narrowReg h.1 a, .narrowEq h.2 a⟩
  | frameReg _ F h => exact ⟨.frameReg h.1 F, .frameEq h.2 F⟩
  | exReg _ h =>
    simp only [Result, stage_wk] at h
    exact ⟨.exReg h.1, .exEq h.2⟩
  | or _ _ h k => exact ⟨.or h.1 k.1, .orEq h.2 k.2⟩
  | roInv d hr G F δ h => exact ChangeExits.invariant d h.1 h.2 hr δ
  | eqEffectReg _ e a h _ _ => exact ⟨.eqEffectReg h.1 (h.2.symmReg.transReg e) a, h.2⟩
  | subEffectReg _ a h => exact ⟨.subEffectReg h.1 a, h.2⟩
  | thenReg _ δ h => exact ⟨.thenReg h.1 δ, .effEq h.2 (LTyR.set_seq _ _ _).symm⟩
  | forgetReg _ h => exact ⟨.forgetReg h.1, h.2⟩
  | _ => exact trivial

theorem staged (d : WithHeap (.reg m L r P ε)) :
    WithHeap (.reg m L (stage true r) P ε) ∧ WithHeap (.eqReg L r (stage true r) P) :=
  replay d

end SSA.HeapObservationCongruence.Proofs
