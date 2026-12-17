module

public import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Hide

/-! Preserve the grade of each typing. Only the equation for a region
is needed at lambda introduction. Label congruences stay aligned
through hiding, meets and total recursion. -/

@[expose] public section
namespace SSA.BasePreservation.ObservationRelay.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k j : sig.LTy}
  {A Y : sig.Ty} {L K : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {t : RTm (model N) Γ l (.lab k)} {b : Bool} {S : Specs (model N)}

variable {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {ε : Fx} {m : Mode}
  {R : Rule → Prop}

local notation "E" => HeapTypicality.effects N

private def Done (S : Specs (model N)) (b : Bool) : Site.J N → Prop
  | .reg m L r P ε => Der S E (.reg m L (relay b r) P ε) ∧ Der S E (.eqReg L r (relay b r) P)
  | .lab m L t M => Der S E (.lab m L (relay b t) M) ∧ Aligned S b L t M
  | _ => True

private theorem same (d : Der S E (.reg m L r P ε)) (eq : relay b r = r) :
    Done S b (.reg m L r P ε) := by
  simp only [Done, eq]
  exact ⟨d, .reflReg (toMode_reg d (Mode.Below.part _))⟩

private theorem atOriginal (L : LTyR (model N) Γ l) : Incl (L.wk (A := Y)).ex L := by
  intro γ x w
  rw [LTyR.at_ex]
  rintro ⟨y, h⟩
  rwa [LTyR.at_wk] at h

private theorem rank (V : LTyR (model N) (Y :: Γ) k) (ρ : (model N).ty Y → (model N).ty Y → Prop)
    (he : ∀ (π : Nom.FinPerm N) a b, ρ a b → ρ (π • a) (π • b)) :
    Incl (V.lower ρ he).ex V.ex := by
  intro γ x w
  rw [LTyR.at_ex, LTyR.at_ex]
  rintro ⟨y, h⟩
  rw [LTyR.at_lower] at h
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, hz⟩

private theorem play {i : Site.J N}
    (ok : R .opFresh → (∀ f, S.fresh f → StagedObservation.stop b f = true) ∨ FreshCongruence S)
    (d : On S E R i) : Done S b i := by
  induction d with
  | stoup => exact ⟨.stoup, .stoup (.refl _)⟩
  | top => exact ⟨.top, .top⟩
  | fst _ _ a => exact ⟨.fst a.1, .fst a.2⟩
  | snd _ _ a => exact ⟨.snd a.1, .snd a.2⟩
  | pair _ _ _ a c => exact ⟨.pair a.1 c.1, .pair a.2 c.2⟩
  | lam _ _ a => exact ⟨.lam a.1, .lam a.2⟩
  | fix _ _ _ a c => exact ⟨.fix a.1 c.1, .fix a.2 c.2 (.refl _)⟩
  | sletLab _ _ _ a c => exact ⟨.sletLab a.1 c.1, .slet a.2 c.2⟩
  | subLab _ _ e a => exact ⟨.subLab a.1 e, a.2.mono (.refl _) e.sound.1⟩
  | narrowLab _ _ e a => exact ⟨.narrowLab a.1 e, a.2.mono e.sound.1 (.refl _)⟩
  | frameLab _ _ F a => exact ⟨.frameLab a.1 F, a.2.frame F⟩
  | forgetLab _ _ a => exact ⟨.forgetLab a.1, a.2⟩
  | thenLab _ _ φ a =>
    refine ⟨.thenLab a.1 φ, a.2.mono ?_ ?_⟩ <;> intro γ x <;> rw [LTyR.at_seq]
  | eqEffectLab _ _ he e u a _ _ =>
    have c := a.2.mono (.refl _) (fun γ x => (LTyR.at_eq_of_set_eq he γ x).ge)
    exact ⟨.eqEffectLab a.1 he (c.derive.symmLab.transLab (toDer e)) (toDer u), c⟩
  | meet _ _ _ a c =>
    refine ⟨.meet a.1 c.1, (a.2.merge c.2).mono ?_ (.refl _)⟩
    intro γ x
    rw [LTyR.at_meet, Set.union_self]
  | exLab _ _ a =>
    simp only [Done, weaken] at a
    exact ⟨.exLab a.1, a.2.hide.mono (atOriginal _) (.refl _)⟩
  | fixTotal _ ρ he wf _ _ a c =>
    simp only [Done, weaken] at c
    refine ⟨.fixTotal ρ he wf a.1 c.1, .fix a.2 ?_ (.refl _)⟩
    exact c.2.hide.mono ((atOriginal _).prod (rank _ ρ he)) (.refl _)
  | app _ _ v g a => exact ⟨.app a.1 v g, .congApp a.2.derive (fun _ => rfl)⟩
  | sletReg _ _ _ a c => exact ⟨.sletReg a.1 c.1, .congSletReg a.2.derive c.2⟩
  | observe _ e hf _ h =>
    obtain ⟨x, a⟩ := StagedObservation.at_witness_of e hf h.1
    exact ⟨x, .transReg (.congObserve e hf h.2) a⟩
  | op v₀ v e d h =>
    simp only [Done, relay]
    split
    · have a := toDer (On.op v₀ v e d)
      exact ⟨a, .reflReg (toMode_reg a (Mode.Below.part _))⟩
    · exact ⟨.op v e h.1, .congOp e (fun _ => rfl) h.2⟩
  | opFresh a v e hf d h =>
    simp only [Done, relay]
    split
    · have t := toDer (On.opFresh a v e hf d)
      exact ⟨t, .reflReg (toMode_reg t (Mode.Below.part _))⟩
    · rename_i cross
      rcases ok a with stop | lift
      · exact (cross (stop _ hf)).elim
      · exact ⟨.opFresh v e hf h.1, lift v e hf h.2⟩
  | abort a v => exact same (toDer (.abort a v)) rfl
  | par a x y f g r _ _ _ => exact same (toDer (.par a x y f g r)) rfl
  | let_ _ _ h => exact ⟨.let_ h.1, .congLet (fun _ => rfl) h.2⟩
  | letpair _ _ h => exact ⟨.letpair h.1, .congLetpair (fun _ => rfl) h.2⟩
  | case _ _ _ h k => exact ⟨.case h.1 k.1, .congCase (fun _ => rfl) h.2 k.2⟩
  | inhale _ _ h => exact ⟨.inhale h.1, .congInhale h.2⟩
  | inhaleTotal _ a _ h => exact ⟨.inhaleTotal a h.1, .congInhale h.2⟩
  | exhale _ e a _ h => exact ⟨.exhale e a h.1, .congExhale e a h.2⟩
  | new _ _ h => exact ⟨.new h.1, .congNew h.2⟩
  | newInhaleTotal _ a _ h =>
    refine ⟨.newInhaleTotal a h.1, .congNew (.congInhale (.conseqEq h.2 ?_))⟩
    exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
  | refillTotal _ e a c _ h =>
    refine ⟨.refillTotal e a c h.1, .congExhale e a (.congInhale (.conseqEq h.2 ?_))⟩
    exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
  | bot => exact ⟨.bot, .botEq _ _⟩
  | conseq _ _ a h => exact ⟨.conseq h.1 a, .conseqEq h.2 a⟩
  | narrowReg _ _ a h => exact ⟨.narrowReg h.1 a, .narrowEq h.2 a⟩
  | frameReg _ _ F h => exact ⟨.frameReg h.1 F, .frameEq h.2 F⟩
  | exReg _ _ h =>
    simp only [Done, weaken] at h
    exact ⟨.exReg h.1, .exEq h.2⟩
  | or _ _ _ h k => exact ⟨.or h.1 k.1, .orEq h.2 k.2⟩
  | roInv _ d hr G F δ h => exact ChangeExits.invariant (toDer d) h.1 h.2 hr δ
  | eqEffectReg _ _ e a h _ _ => exact ⟨.eqEffectReg h.1 (h.2.symmReg.transReg (toDer e)) (toDer a), h.2⟩
  | subEffectReg _ _ a h => exact ⟨.subEffectReg h.1 a, h.2⟩
  | thenReg _ _ δ h => exact ⟨.thenReg h.1 δ, .effEq h.2 (LTyR.set_seq _ _ _).symm⟩
  | forgetReg _ _ h => exact ⟨.forgetReg h.1, h.2⟩
  | _ => exact trivial

theorem regionAll (h : FreshCongruence S) (d : Der S E (.reg m L r P ε)) :
    Der S E (.reg m L (relay true r) P ε) ∧ Der S E (.eqReg L r (relay true r) P) :=
  play (b := true) (fun _ => .inr h) (toOn d)

theorem labelAll (h : FreshCongruence S) (d : Der S E (.lab m L t M)) :
    Der S E (.lab m L (relay true t) M) ∧ Der S E (.eqLab L t (relay true t) M) :=
  let a := play (b := true) (fun _ => .inr h) (toOn d)
  ⟨a.1, a.2.derive⟩

private theorem stopFresh (ok : R .opFresh → b = false) (a : R .opFresh) :
    ∀ f, (specs N).fresh f → StagedObservation.stop b f = true := by
  rintro f rfl
  rw [ok a]
  rfl

theorem region (ok : R .opFresh → b = false) (d : On (specs N) E R (.reg m L r P ε)) :
    Proven (.reg m L (relay b r) P ε) ∧ Proven (.eqReg L r (relay b r) P) :=
  play (fun h => .inl (stopFresh ok h)) d

theorem label (ok : R .opFresh → b = false) (d : On (specs N) E R (.lab m L t M)) :
    Proven (.lab m L (relay b t) M) ∧ Proven (.eqLab L t (relay b t) M) :=
  let a := play (fun h => .inl (stopFresh ok h)) d
  ⟨a.1, a.2.derive⟩

end SSA.BasePreservation.ObservationRelay.Proofs
