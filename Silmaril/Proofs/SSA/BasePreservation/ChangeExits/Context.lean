module

public import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Steps

/-! Extend the proof for Generation.Generate to active read-only invariance
and both changes of grade. Only allocation needs a separate comparison. -/

public section

namespace SSA.BasePreservation.ChangeExits.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}
  {μ : Mode} {L K : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}
  {r t : RTm (model N) Γ l .reg}

private theorem edit_wk (c : Edit r t) (A : sig.Ty) : Edit (r.wk (A := A)) t.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact edit_subst c _

private theorem as_part (d : Proven (.reg μ L r P ε)) : Proven (.reg .part L r P ε) :=
  toMode_reg d (Mode.Below.part _)

private theorem reverse {u : Reg sig Γ l} (c : RootBeta.ValueStep (embed (model N) u) r)
    (d : Proven (.reg μ L r P ε)) :
    Proven (.reg μ L (embed (model N) u) P ε) ∧ Proven (.eqReg L r (embed (model N) u) P) :=
  let h := ValueExpansion.expand c d
  ⟨h.1, h.2.symmReg⟩

private theorem not_inhale {u : Reg sig Γ l} {Q : Assn (model N) (A :: Γ)}
    {a : RTm (model N) (A :: Γ) l .reg}
    (c : RootBeta.ValueStep (embed (model N) u) (.inhale A Q a)) : False := by
  obtain ⟨v, _, h⟩ := c.toContract.reflect
  cases v <;> cases h

private theorem alloc_eq {v : Tm sig .pure Γ (sig.esrc .alloc)} {x y : RTm (model N) (Addr :: Γ) l .reg}
    (e : Allocation v x y) (a : Proven (.reg μ L (.op .alloc v x) P ε))
    (b : Proven (.reg μ L (.op .alloc v y) P ε)) : Proven (.eqReg L (.op .alloc v x) (.op .alloc v y) P) := by
  have h := e (Subst.id _)
  simp only [RuleCorrespondence.subst_identity] at h
  exact region a b ((h.frameEq .top).conseqEq (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩))

private theorem change_pick {u v : RTm (model N) (Addr :: Γ) l .reg}
    (h : Proven (.reg μ L.wk v (Assn.emp.star P.wk) ε))
    (e : Proven (.eqReg L.wk u v (Assn.emp.star P.wk))) :
    Proven (.reg μ L (.new v) P (Fx.none.both ε)) ∧ Proven (.eqReg L (.inhale Addr .emp u) (.new v) P) := by
  have hn : Proven (.reg μ L (.new v) P (Fx.detNb.both ε)) := .new (𝓔 := HeapTypicality.effects N)
    (ε := ε) (.conseq h (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp w)⟩))
  have hi := Der.inhale (𝓔 := HeapTypicality.effects N) (ε := ε) (as_part h)
  have he := Der.newInhale v (fun x => ⟨x, rfl⟩) (as_part hn) hi
  exact ⟨.subEffectReg hn ⟨fun a => a.1.elim, fun a => a.1.elim, fun a => a.1.elim⟩,
    .transReg (.congInhale e) (.symmReg he)⟩

private theorem pair_pick {u v : RTm (model N) (Addr :: Γ) l .reg} {G : Assn (model N) Γ}
    (h : Proven (.reg μ L.wk v ((Assn.emp.star P.wk).and G.wk) ε))
    (e : Proven (.eqReg L.wk u v ((Assn.emp.star P.wk).and G.wk))) :
    Proven (.reg μ L (.new v) (P.and G) (Fx.none.both ε)) ∧
      Proven (.eqReg L (.inhale Addr .emp u) (.new v) (P.and G)) := by
  have hp : (Assn.emp.star (P.and G).wk).Entails ((Assn.emp.star P.wk).and (G.wk (A := Addr))) := by
    rintro δ w ⟨_, q, rfl, ⟨hq, hg⟩, hj⟩
    rw [join_func (join_comm hj) (join_emp q)]
    exact ⟨⟨emp, q, rfl, hq, join_comm (join_emp q)⟩, hg⟩
  exact change_pick (.conseq h hp) (.conseqEq e hp)

private def Recode : Site.J N → Prop
  | .reg μ L r P ε => ∀ t, Edit r t → Proven (.reg μ L t P ε) ∧ Proven (.eqReg L r t P)
  | _ => True

set_option maxHeartbeats 2000000 in
private theorem recode {j : Site.J N} (d : Proven j) : Recode j := by
  have orig := d
  induction d
  all_goals try exact trivial
  all_goals intro u c
  case roInv d hr G F δ ih =>
    obtain ⟨h, e⟩ := ih d _ c
    exact invariant d h e hr δ
  case eqEffectReg d e a ih _ _ =>
    obtain ⟨h, g⟩ := ih d _ c
    exact ⟨.eqEffectReg h (g.symmReg.transReg e) a, g⟩
  case conseq hp ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.conseq h hp, .conseqEq e hp⟩
  case narrowReg sub ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.narrowReg h sub, .narrowEq e sub⟩
  case subEffectReg sub ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.subEffectReg h sub, e⟩
  case frameReg F ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.frameReg h F, .frameEq e F⟩
  case thenReg δ ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.thenReg h δ, .effEq e (LTyR.set_seq _ _ _).symm⟩
  case forgetReg ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.forgetReg h, e⟩
  case or ih ik =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    obtain ⟨g, a⟩ := ik (by assumption) _ c
    exact ⟨.or h g, .orEq e a⟩
  case exReg ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ (edit_wk c _)
    exact ⟨.exReg h, .exEq e⟩
  case bot => exact ⟨.bot, .botEq _ _⟩
  all_goals cases c
  all_goals try exact RootBeta.ValueStep.contract (by assumption) orig
  all_goals try exact reverse (by assumption) orig
  case new.discard h => rw [h] at orig ⊢; exact DiscardName.contract orig
  case newInhaleTotal.discard h => rw [h] at orig ⊢; exact DiscardName.contract orig
  all_goals try exact Coarse.contract_unit orig
  all_goals try exact ⟨orig, .reflReg (as_part orig)⟩
  case sletReg.slet d k _ i _ c =>
    obtain ⟨h, e⟩ := i k _ c
    have l := toMode_lab d (Mode.Below.part _)
    exact ⟨.sletReg d h, .congSletReg (.reflLab l) e⟩
  case let_.let_ d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.let_ h, .congLet (fun _ => rfl) e⟩
  case letpair.letpair d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.letpair h, .congLetpair (fun _ => rfl) e⟩
  case case.case d k i j _ _ b c =>
    obtain ⟨h, e⟩ := i d _ b
    obtain ⟨g, a⟩ := j k _ c
    exact ⟨.case h g, .congCase (fun _ => rfl) e a⟩
  case op.op d i _ _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.op _ _ h, .congOp _ (fun _ => rfl) e⟩
  case op.alloc _ c _ d i =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.op _ _ h, .congOp _ (fun _ => rfl) e⟩
  case opFresh.alloc he c _ hf d i =>
    obtain ⟨h, _⟩ := i d _ c
    exact ⟨.opFresh _ _ hf h, alloc_eq he orig (.opFresh _ _ hf h)⟩
  case opFresh.op hf _ _ hn _ _ => exact (hn hf).elim
  case inhale.pick c d i =>
    obtain ⟨h, e⟩ := i d _ c
    exact change_pick h e
  case inhaleTotal.pick c _ d i =>
    obtain ⟨h, e⟩ := i d _ c
    exact change_pick h e
  case inhale.inhale d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.inhale h, .congInhale e⟩
  case inhaleTotal.inhale ha d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.inhaleTotal ha h, .congInhale e⟩
  case exhale.exhale v hd d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.exhale v hd h, .congExhale v hd e⟩
  case observe.observe v hd d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.observe v hd h, .congObserve v hd e⟩
  case new.new d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.new h, .congNew e⟩
  case newInhaleTotal.new ha d i _ c =>
    cases c with
    | contract h => cases h with | value _ a => exact a.elim
    | expand h => exact (not_inhale h).elim
    | same => exact ⟨orig, .reflReg (as_part orig)⟩
    | inhale _ c =>
      obtain ⟨h, e⟩ := i d _ c
      refine ⟨.newInhaleTotal ha h, .congNew (.congInhale (.conseqEq e ?_))⟩
      exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
    | pick c =>
      obtain ⟨h, e⟩ := i d _ c
      have he := pair_pick h e
      exact ⟨.new he.1, .congNew he.2⟩
  case refillTotal.exhale v hd ha d i _ c =>
    cases c with
    | contract h => cases h with | value _ a => exact a.elim
    | expand h => exact (not_inhale h).elim
    | same => exact ⟨orig, .reflReg (as_part orig)⟩
    | inhale _ c =>
      obtain ⟨h, e⟩ := i d _ c
      refine ⟨.refillTotal v hd ha h, .congExhale v hd (.congInhale (.conseqEq e ?_))⟩
      exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
    | pick c =>
      obtain ⟨h, e⟩ := i d _ c
      have he := pair_pick h e
      exact ⟨.exhale v hd he.1, .congExhale v hd he.2⟩

theorem apply_edit (c : Edit r t) (d : Proven (.reg μ L r P ε)) :
    Proven (.reg μ L t P ε) ∧ Proven (.eqReg L r t P) :=
  recode d _ c

end SSA.BasePreservation.ChangeExits.Proofs
