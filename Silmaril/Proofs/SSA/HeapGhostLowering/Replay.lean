module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Actions
public import Silmaril.Proofs.SSA.HeapGhostLowering.Substitution
public import Silmaril.Proofs.SSA.HeapGhostLowering.Hide

/-! Replay arbitrary typings along the chosen pass, adapting the
ObservationRelay induction. A paired rule can cover a selected
empty location inhale, so reconstruct that total premise separately. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std SepAlg BaseStructure BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {Y : sig.Ty}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r t : RTm (model N) Γ l .reg} {ε : Fx} {M : LTyR (model N) Γ k} {x y : RTm (model N) Γ l (.lab k)}

private def Works : Site.J N → Prop
  | .reg m L r P ε => ∀ {t}, Pass r t → Result m L r t P ε
  | .lab m L x M => ∀ {y}, Pass x y → WithHeap (.lab m L y M) ∧ Aligned N L x y M
  | _ => True

private theorem keep (d : WithHeap (.reg m L r P ε)) : Result m L r r P ε :=
  ⟨d, .reflReg (toMode_reg d (Mode.Below.part _))⟩

private theorem paired {Q : Assn (model N) (Addr :: Γ)} {u : RTm (model N) (Addr :: Γ) l .reg}
    {t : RTm (model N) Γ l .reg} (z : Head (.inhale Addr Q u) t)
    (d : WithHeap (.reg .tot L.wk u (Q.star P.wk) ε)) :
    Result .tot L (.inhale Addr Q u) t P (Fx.none.both ε) := by
  cases z
  have g : (Assn.emp (I := model N) (Γ := Addr :: Γ)).Avail :=
    fun _ w => ⟨Classical.choice (inferInstance : Nonempty N), emp, rfl, w, join_emp w⟩
  exact takeName (.inhaleTotal g d) (dropFlags d)

private theorem toPaired {A : sig.Ty} {Q : Assn (model N) (A :: Γ)} {F G : Assn (model N) Γ}
    (pure : ∀ γ u v, u ∈ G.sat γ → v ∈ G.sat γ) :
    (Q.star (F.and G).wk).Entails ((Q.star F.wk).and G.wk) :=
  fun γ _ ⟨p, q, hp, ⟨hq, b⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, pure γ.1 _ _ b⟩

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

private theorem replay {j : Site.J N} (d : WithHeap j) : Works j := by
  induction d with
  | stoup => intro y z; cases z; exact ⟨.stoup, .stoup (.refl _)⟩
  | top => intro y z; cases z; exact ⟨.top, .top⟩
  | fst _ a => intro y z; cases z with | fst p => exact ⟨.fst (a p).1, .fst (a p).2⟩
  | snd _ a => intro y z; cases z with | snd p => exact ⟨.snd (a p).1, .snd (a p).2⟩
  | pair _ _ a c =>
    intro y z; cases z with | pair p q => exact ⟨.pair (a p).1 (c q).1, .pair (a p).2 (c q).2⟩
  | lam _ a => intro y z; cases z with | lam p => exact ⟨.lam (a p).1, .lam (a p).2⟩
  | fix _ _ a c =>
    intro y z; cases z with | fix p q => exact ⟨.fix (a p).1 (c q).1, .fix (a p).2 (c q).2 (.refl _)⟩
  | sletLab _ _ a c =>
    intro y z; cases z with | slet p q => exact ⟨.sletLab (a p).1 (c q).1, .slet (a p).2 (c q).2⟩
  | subLab _ e a => exact fun z => ⟨.subLab (a z).1 e, (a z).2.mono (.refl _) e.sound.1⟩
  | narrowLab _ e a => exact fun z => ⟨.narrowLab (a z).1 e, (a z).2.mono e.sound.1 (.refl _)⟩
  | frameLab _ F a => exact fun z => ⟨.frameLab (a z).1 F, (a z).2.frame F⟩
  | forgetLab _ a => exact fun z => ⟨.forgetLab (a z).1, (a z).2⟩
  | thenLab _ φ a =>
    intro y z
    refine ⟨.thenLab (a z).1 φ, (a z).2.mono ?_ ?_⟩ <;> intro γ x <;> rw [LTyR.at_seq]
  | eqEffectLab _ he e u a _ _ =>
    intro y z
    have c := (a z).2.mono (.refl _) (fun γ x => (LTyR.at_eq_of_set_eq he γ x).ge)
    exact ⟨.eqEffectLab (a z).1 he (c.derive.symmLab.transLab e) u, c⟩
  | meet _ _ a c =>
    intro y z
    refine ⟨.meet (a z).1 (c z).1, ((a z).2.merge (c z).2).mono ?_ (.refl _)⟩
    intro γ x
    rw [LTyR.at_meet, Set.union_self]
  | exLab _ a =>
    intro y z
    obtain ⟨h, e⟩ := a (passWk z _)
    exact ⟨.exLab h, (e.hide z).mono (atOriginal _) (.refl _)⟩
  | fixTotal ρ he wf _ _ a c =>
    intro y z
    cases z with
    | fix p q =>
      obtain ⟨h, e⟩ := c (passWk q _)
      refine ⟨.fixTotal ρ he wf (a p).1 h, .fix (a p).2 ?_ (.refl _)⟩
      exact (e.hide q).mono ((atOriginal _).prod (rank _ ρ he)) (.refl _)
  | abort v =>
    intro t z
    cases z with
    | keep => exact keep (.abort v)
    | head q => cases q
  | par x y f g r _ _ _ =>
    intro t z
    cases z with
    | keep => exact keep (.par x y f g r)
    | head q => cases q
  | app b v g a =>
    intro t z
    cases z with
    | keep => exact keep (.app b v g)
    | head q => cases q
    | app _ p => exact ⟨.app (a p).1 v g, .congApp (a p).2.derive (fun _ => rfl)⟩
  | sletReg x y a c =>
    intro t z
    cases z with
    | keep => exact keep (.sletReg x y)
    | head q => cases q
    | slet p q => exact ⟨.sletReg (a p).1 (c q).1, .congSletReg (a p).2.derive (c q).2⟩
  | observe e hf h a =>
    intro t z
    cases z with
    | keep => exact keep (.observe e hf h)
    | head q => cases q
    | observe _ p => exact ⟨.observe e hf (a p).1, .congObserve e hf (a p).2⟩
  | op v e h a =>
    intro t z
    cases z with
    | keep => exact keep (.op v e h)
    | head q => cases q
    | op _ p => exact ⟨.op v e (a p).1, .congOp e (fun _ => rfl) (a p).2⟩
  | opFresh v e hf h a =>
    intro t z
    cases z with
    | keep => exact keep (.opFresh v e hf h)
    | head q => cases q
    | op _ p => exact ⟨.opFresh v e hf (a p).1, HeapWeakening.congruence v e hf (a p).2⟩
  | let_ h a =>
    intro t z
    cases z with
    | keep => exact keep (.let_ h)
    | head q => cases q
    | let_ _ p => exact ⟨.let_ (a p).1, .congLet (fun _ => rfl) (a p).2⟩
  | letpair h a =>
    intro t z
    cases z with
    | keep => exact keep (.letpair h)
    | head q => cases q
    | letpair _ p => exact ⟨.letpair (a p).1, .congLetpair (fun _ => rfl) (a p).2⟩
  | case h g a c =>
    intro t z
    cases z with
    | keep => exact keep (.case h g)
    | head q => cases q
    | case _ p q => exact ⟨.case (a p).1 (c q).1, .congCase (fun _ => rfl) (a p).2 (c q).2⟩
  | inhale h a =>
    intro t z
    cases z with
    | keep => exact keep (.inhale h)
    | head q =>
      cases q
      exact takeName (.inhale h) (dropFlags h)
    | inhale _ p => exact ⟨.inhale (a p).1, .congInhale (a p).2⟩
  | inhaleTotal g h a =>
    intro t z
    cases z with
    | keep => exact keep (.inhaleTotal g h)
    | head q =>
      cases q
      exact takeName (.inhaleTotal g h) (dropFlags h)
    | inhale _ p => exact ⟨.inhaleTotal g (a p).1, .congInhale (a p).2⟩
  | exhale e hf h a =>
    intro t z
    cases z with
    | keep => exact keep (.exhale e hf h)
    | head q =>
      cases q with
      | exchange change =>
        refine refill change (.exhale e hf h) (hideUnit (.conseq (peel (withheld (refillBlock change)) h) ?_))
        exact fun _ _ ⟨p, f, hp, hf, j⟩ => ⟨p, f, hp, ⟨hf, rfl⟩, j⟩
    | exhale _ p => exact ⟨.exhale e hf (a p).1, .congExhale e hf (a p).2⟩
  | new h a =>
    intro t z
    cases z with
    | keep => exact keep (.new h)
    | head q =>
      cases q with
      | allocate v k =>
        apply allocate (.new h)
        refine .conseq (peel (cellBlock _ _) h) ?_
        exact fun _ _ ⟨⟨p, f, hp, hf, j⟩, a⟩ => ⟨p, f, hp, ⟨hf, a⟩, j⟩
    | new p => exact ⟨.new (a p).1, .congNew (a p).2⟩
  | newInhaleTotal g h a =>
    intro t z
    cases z with
    | keep => exact keep (.newInhaleTotal g h)
    | head q =>
      cases q with
      | allocate v k => exact allocate (.newInhaleTotal g h) (hideUnit (dropFlags h))
    | new p =>
      cases p with
      | keep => exact keep (.newInhaleTotal g h)
      | head b =>
        cases b with
        | pick =>
          have x := paired (.pick _) (.conseq h (toPaired (fun _ _ _ v => v)))
          exact ⟨.new x.1, .congNew x.2⟩
      | inhale _ b =>
        refine ⟨.newInhaleTotal g (a b).1, .congNew (.congInhale (.conseqEq (a b).2 ?_))⟩
        exact toPaired (fun _ _ _ v => v)
  | refillTotal e hf g h a =>
    intro t z
    cases z with
    | keep => exact keep (.refillTotal e hf g h)
    | head q =>
      cases q with
      | exchange change =>
        exact refill change (.refillTotal e hf g h) (hideUnit (hideUnit (.conseq (dropFlags h)
          (fun _ _ hw => ⟨hw, rfl⟩))))
    | exhale _ p =>
      cases p with
      | keep => exact keep (.refillTotal e hf g h)
      | head b =>
        cases b with
        | pick =>
          have x := paired (.pick _) (.conseq h (toPaired (fun _ _ _ v => v)))
          exact ⟨.exhale e hf x.1, .congExhale e hf x.2⟩
      | inhale _ b =>
        refine ⟨.refillTotal e hf g (a b).1, .congExhale e hf (.congInhale (.conseqEq (a b).2 ?_))⟩
        exact toPaired (fun _ _ _ v => v)
  | bot => exact fun _ => ⟨.bot, .botEq _ _⟩
  | conseq _ e a => exact fun z => ⟨.conseq (a z).1 e, .conseqEq (a z).2 e⟩
  | narrowReg _ e a => exact fun z => ⟨.narrowReg (a z).1 e, .narrowEq (a z).2 e⟩
  | frameReg _ F a => exact fun z => ⟨.frameReg (a z).1 F, .frameEq (a z).2 F⟩
  | exReg _ a => exact fun z => ⟨.exReg (a (passWk z _)).1, .exEq (a (passWk z _)).2⟩
  | or _ _ a b => exact fun z => ⟨.or (a z).1 (b z).1, .orEq (a z).2 (b z).2⟩
  | roInv d hr G F δ a => exact fun z => ChangeExits.invariant d (a z).1 (a z).2 hr δ
  | eqEffectReg _ e p a _ _ => exact fun z => ⟨.eqEffectReg (a z).1 ((a z).2.symmReg.transReg e) p, (a z).2⟩
  | subEffectReg _ e a => exact fun z => ⟨.subEffectReg (a z).1 e, (a z).2⟩
  | thenReg _ δ a => exact fun z => ⟨.thenReg (a z).1 δ, .effEq (a z).2 (LTyR.set_seq _ _ _).symm⟩
  | forgetReg _ a => exact fun z => ⟨.forgetReg (a z).1, (a z).2⟩
  | _ => exact trivial

theorem region (z : Lowers r t) (d : WithHeap (.reg m L r P ε)) : Result m L r t P ε := by
  induction z with
  | refl => exact keep d
  | tail _ p a =>
    obtain ⟨h, e⟩ := replay a.1 p
    exact ⟨h, a.2.transReg e⟩

theorem label (z : Lowers x y) (d : WithHeap (.lab m L x M)) :
    WithHeap (.lab m L y M) ∧ WithHeap (.eqLab L x y M) := by
  induction z with
  | refl => exact ⟨d, .reflLab (toMode_lab d (Mode.Below.part _))⟩
  | tail _ p a =>
    obtain ⟨h, e⟩ := replay a.1 p
    exact ⟨h, a.2.transLab e.derive⟩

end SSA.HeapGhostLowering.Proofs
