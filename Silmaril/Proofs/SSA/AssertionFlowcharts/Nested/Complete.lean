module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Exit

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open PureLoop.Proofs (chain rev)
open AssertionCompleteness.Pointers (unrestricted)

variable {r s : RTm I Γ l .reg}

private def outcome (r : RTm I Γ l .reg) (f : Route l A) : Assn I (A :: Γ) :=
  .pure (fun δ => r.den δ.1 = Tree.ret (f.inj I δ.2)) (by
    rintro π ⟨γ, x⟩ h
    change r.den (π • γ) = Tree.ret (f.inj I (π • x))
    rw [Route.smul_inj, ← Tree.smul_ret, ← h]
    exact (RTm.den_smul π r γ).symm)

private def silent (r : RTm I Γ l .reg) : Assn I Γ :=
  .pure (fun γ => r.den γ = ⊥) (by
    intro π γ h
    exact (RTm.den_smul π r γ).symm.trans ((congrArg (π • ·) h).trans (Tree.smul_bot π)))

/-- All values of a record are injected leaf arguments. -/
private theorem routes (y : I.lab l) : ∃ (A : S.Ty) (f : Route l A) (x : I.ty A), f.inj I x = y := by
  induction l with
  | top => exact y.elim
  | arr A => exact ⟨A, .here, y, rfl⟩
  | prod _ _ ia ib =>
    cases y with
    | inl y => obtain ⟨A, f, x, rfl⟩ := ia y; exact ⟨A, .left f, x, rfl⟩
    | inr y => obtain ⟨A, f, x, rfl⟩ := ib y; exact ⟨A, .right f, x, rfl⟩

variable (E : PureEffects e) (hr : Pure r) (hs : Pure s)
include E hr hs

/-- Disjoin over the finite record shape, existentially binding the
common argument. There is no enumeration of argument values. -/
private theorem returning (F : ∀ {A}, Route k A → Route l A) :
    ∃ Q : Assn I Γ, RegEq sg e r s Q ∧ ∀ A (f : Route k A) γ x w,
      r.den γ = Tree.ret ((F f).inj I x) → s.den γ = Tree.ret ((F f).inj I x) → w ∈ Q.sat γ := by
  induction k with
  | top => exact ⟨.bot, ⟨_, .botEq⟩, fun _ f => nomatch f⟩
  | arr A =>
    let f := F .here
    let U := (outcome r f).and (outcome s f)
    have jump {t : RTm I Γ l .reg} (ht : Pure t) (h : U.Entails (outcome t f)) :
        RegEq sg e t.wk (.app (f.proj .stoup) (.var .z)) U := by
      apply exits E (pure_wk ht)
      rintro ⟨γ, x⟩ w hw
      rw [RTm.den_wk]
      simpa only [Model.val, Model.var] using (show t.den γ = Tree.ret (f.inj I x) from h _ hw)
    have q := chain (jump hr (fun _ _ h => h.1)) (rev (jump hs (fun _ _ h => h.2)))
    rw [← free_wk] at q
    refine ⟨U.ex, ⟨_, q.choose_spec.exEq⟩, ?_⟩
    intro B g
    cases g
    exact fun _ x _ a b => ⟨x, a, b⟩
  | prod a b ia ib =>
    obtain ⟨P, p, hp⟩ := ia (fun f => F (.left f))
    obtain ⟨Q, q, hq⟩ := ib (fun f => F (.right f))
    refine ⟨P.or Q, ⟨_, p.choose_spec.orEq q.choose_spec⟩, ?_⟩
    intro A f γ x w h h'
    cases f with
    | left f => exact .inl (hp A f γ x w h h')
    | right f => exact .inr (hq A f γ x w h h')

theorem derive {P : Assn I Γ} (h : ∀ γ, (P.sat γ).Nonempty → r.den γ = s.den γ) :
    Control sg e (unrestricted I Γ l) r s P := by
  obtain ⟨Q, q, hit⟩ := returning (sg := sg) E hr hs (k := l) (fun f => f)
  let D := (silent r).and (silent s)
  have d : RegEq sg e r s D :=
    chain (diverges E hr (fun _ _ hw => hw.1)) (rev (diverges E hs (fun _ _ hw => hw.2)))
  have cover : P.Entails (Q.or D) := by
    intro γ w hw
    have agree := h γ ⟨w, hw⟩
    rcases leaves hr γ with hn | ⟨y, he⟩
    · exact .inr ⟨hn, agree.symm.trans hn⟩
    obtain ⟨A, f, x, rfl⟩ := routes y
    exact .inl (hit A f γ x w he (agree.symm.trans he))
  exact ⟨_, ((q.choose_spec.orEq d.choose_spec).conseqEq (h2 := cover)).effEq (h2 := LTyR.set_set ..)⟩

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
