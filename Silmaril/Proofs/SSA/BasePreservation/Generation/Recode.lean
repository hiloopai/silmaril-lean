module

public import Silmaril.Proofs.SSA.BasePreservation.Generation.Head

/-! Rewrite the region spine with regular typings. Keep equations
free of replacement for later reindexing. -/

public section

namespace SSA.BasePreservation.Generation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}

variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}
  {r t : RTm (model N) Γ l .reg}

theorem generate_subst (c : Generate r t) (σ : Subst Γ Δ) : Generate (r.subst σ) (t.subst σ) := by
  induction c generalizing Δ with
  | same => exact .same _
  | pick _ h => exact .pick (h _)
  | slet _ _ h => exact .slet _ (h _)
  | let_ _ _ h => exact .let_ _ (h _)
  | letpair _ _ h => exact .letpair _ (h _)
  | case _ _ _ h i => exact .case _ (h _) (i _)
  | op _ a _ h => exact .op _ a (h _)
  | inhale _ _ h => exact .inhale _ (h _)
  | exhale _ _ h => exact .exhale _ (h _)
  | observe _ _ h => exact .observe _ (h _)
  | new _ h => exact .new (h _)

private theorem generate_wk (c : Generate r t) (A : sig.Ty) : Generate (r.wk (A := A)) t.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact generate_subst c _

abbrev D := On (specs N) (HeapTypicality.effects N) Regular
abbrev E := On (specs N) (HeapTypicality.effects N) NoReplace

local macro "ok" : term => `(by first | unfold Regular; decide | unfold NoReplace; decide)

private theorem part (d : D (.reg μ L r P ε)) : E (.reg .part L r P ε) :=
  onMode_reg ok (regular_insert d trivial) (Mode.Below.part _)

private theorem change_pick {u v : RTm (model N) (Addr :: Γ) l .reg}
    (h : D (.reg μ L.wk v (Assn.emp.star P.wk) ε))
    (e : E (.eqReg L.wk u v (Assn.emp.star P.wk))) :
    D (.reg μ L (.new v) P (Fx.none.both ε)) ∧ E (.eqReg L (.inhale Addr .emp u) (.new v) P) := by
  have hn : D (.reg μ L (.new v) P (Fx.detNb.both ε)) := .new (𝓔 := HeapTypicality.effects N)
    (ε := ε) ok (.conseq ok h (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp w)⟩))
  have hi := On.inhale (𝓔 := HeapTypicality.effects N) (ε := ε) ok (part h)
  have he := On.newInhale ok v (fun x => ⟨x, rfl⟩) (part hn) hi
  exact ⟨.subEffectReg ok hn ⟨fun a => a.1.elim, fun a => a.1.elim, fun a => a.1.elim⟩,
    .transReg ok (.congInhale ok e) (.symmReg ok he)⟩

private theorem pair_pick {u v : RTm (model N) (Addr :: Γ) l .reg} {G : Assn (model N) Γ}
    (h : D (.reg μ L.wk v ((Assn.emp.star P.wk).and G.wk) ε))
    (e : E (.eqReg L.wk u v ((Assn.emp.star P.wk).and G.wk))) :
    D (.reg μ L (.new v) (P.and G) (Fx.none.both ε)) ∧
      E (.eqReg L (.inhale Addr .emp u) (.new v) (P.and G)) := by
  have hp : (Assn.emp.star (P.and G).wk).Entails ((Assn.emp.star P.wk).and (G.wk (A := Addr))) := by
    rintro δ w ⟨_, q, rfl, ⟨hq, hg⟩, hj⟩
    rw [join_func (join_comm hj) (join_emp q)]
    exact ⟨⟨emp, q, rfl, hq, join_comm (join_emp q)⟩, hg⟩
  exact change_pick (.conseq ok h hp) (.conseqEq ok e hp)

private def Recode : Site.J N → Prop
  | .reg μ L r P ε => ∀ t, Generate r t → D (.reg μ L t P ε) ∧ E (.eqReg L r t P)
  | _ => True

private theorem recode {j : Site.J N} (d : D j) : Recode j := by
  have orig := d
  induction d
  all_goals try exact trivial
  case roInv => exact ((show Regular .roInv by assumption).1 rfl).elim
  case eqEffectReg => exact ((show Regular .eqEffectReg by assumption).2.1 rfl).elim
  all_goals intro u c
  case conseq hp ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.conseq ok h hp, .conseqEq ok e hp⟩
  case narrowReg sub ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.narrowReg ok h sub, .narrowEq ok e sub⟩
  case subEffectReg sub ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.subEffectReg ok h sub, e⟩
  case frameReg F ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.frameReg ok h F, .frameEq ok e F⟩
  case thenReg δ ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.thenReg ok h δ, .effEq ok e (LTyR.set_seq _ _ _).symm⟩
  case forgetReg ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    exact ⟨.forgetReg ok h, e⟩
  case or ih ik =>
    obtain ⟨h, e⟩ := ih (by assumption) _ c
    obtain ⟨g, a⟩ := ik (by assumption) _ c
    exact ⟨.or ok h g, .orEq ok e a⟩
  case exReg ih =>
    obtain ⟨h, e⟩ := ih (by assumption) _ (generate_wk c _)
    exact ⟨.exReg ok h, .exEq ok e⟩
  case bot => exact ⟨.bot ok, .botEq ok _ _⟩
  all_goals cases c
  all_goals try exact ⟨orig, .reflReg ok (part orig)⟩
  case sletReg.slet d k _ i _ c =>
    obtain ⟨h, e⟩ := i k _ c
    have l := onMode_lab ok (regular_insert d trivial) (Mode.Below.part _)
    exact ⟨.sletReg ok d h, .congSletReg ok (.reflLab ok l) e⟩
  case let_.let_ d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.let_ ok h, .congLet ok (fun _ => rfl) e⟩
  case letpair.letpair d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.letpair ok h, .congLetpair ok (fun _ => rfl) e⟩
  case case.case d k i j _ _ b c =>
    obtain ⟨h, e⟩ := i d _ b
    obtain ⟨g, a⟩ := j k _ c
    exact ⟨.case ok h g, .congCase ok (fun _ => rfl) e a⟩
  case op.op d i _ _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.op ok _ _ h, .congOp ok _ (fun _ => rfl) e⟩
  case opFresh.op hf _ _ hn _ _ => exact (hn hf).elim
  case inhale.pick c d i =>
    obtain ⟨h, e⟩ := i d _ c
    exact change_pick h e
  case inhaleTotal.pick c _ d i =>
    obtain ⟨h, e⟩ := i d _ c
    exact change_pick h e
  case inhale.inhale d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.inhale ok h, .congInhale ok e⟩
  case inhaleTotal.inhale ha d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.inhaleTotal ok ha h, .congInhale ok e⟩
  case exhale.exhale v hd d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.exhale ok v hd h, .congExhale ok v hd e⟩
  case observe.observe v hd d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.observe ok v hd h, .congObserve ok v hd e⟩
  case new.new d i _ c =>
    obtain ⟨h, e⟩ := i d _ c
    exact ⟨.new ok h, .congNew ok e⟩
  case newInhaleTotal.new ha d i _ c =>
    cases c with
    | same => exact ⟨orig, .reflReg ok (part orig)⟩
    | inhale _ c =>
      obtain ⟨h, e⟩ := i d _ c
      refine ⟨.newInhaleTotal ok ha h, .congNew ok (.congInhale ok (.conseqEq ok e ?_))⟩
      exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
    | pick c =>
      obtain ⟨h, e⟩ := i d _ c
      have he := pair_pick h e
      exact ⟨.new ok he.1, .congNew ok he.2⟩
  case refillTotal.exhale v hd ha d i _ c =>
    cases c with
    | same => exact ⟨orig, .reflReg ok (part orig)⟩
    | inhale _ c =>
      obtain ⟨h, e⟩ := i d _ c
      refine ⟨.refillTotal ok v hd ha h, .congExhale ok v hd (.congInhale ok (.conseqEq ok e ?_))⟩
      exact fun _ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩ => ⟨⟨p, q, hp, hq, j⟩, hf⟩
    | pick c =>
      obtain ⟨h, e⟩ := i d _ c
      have he := pair_pick h e
      exact ⟨.exhale ok v hd he.1, .congExhale ok v hd he.2⟩

theorem regular (c : Generate r t) (d : D (.reg μ L r P ε)) :
    D (.reg μ L t P ε) ∧ E (.eqReg L r t P) := recode d _ c

end SSA.BasePreservation.Generation.Proofs
