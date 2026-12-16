module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Guard

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

open Partial.Proofs (Good)

private def Check (sg : Specs I) (e : EffAlg I) : {a : S.CTy} → RTm I Γ l a → Prop
  | .reg, t => ∀ (L : LTyR I Γ l) (P : Assn I Γ), One L →
      (∀ γ w, w ∈ P.sat γ → Good L γ w (t.den γ)) → Der sg e (.reg .part L t P e.one)
  | .lab k, t => ∀ (L : LTyR I Γ l) (M : LTyR I Γ k), One L → One M →
      (∀ γ x w, w ∈ M.at γ x → Good L γ w (t.den γ x)) → Der sg e (.lab .part L t M)

private theorem check_fix {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k j) (.lab j)}
    (hs : Check sg e s) (ht : Check sg e t) : Check sg e (.fix s t) := by
  intro L M hL _ h
  obtain ⟨K, hK, hk⟩ := guards L s
  obtain ⟨J, hJ, hj⟩ := guards L (.fix s t)
  have a := hs L K hL hK (fun γ x w hw => (hk γ x w).mp hw)
  have inv γ x w (hw : w ∈ J.at γ x) : Good (.prod K J) γ w (t.den γ x) := by
    have hh := (hj γ x w).mp hw
    rw [RTm.den_fix_beta, RTm.den_ssubst] at hh
    apply Good.bind hh
    rintro (y | y) hy
    · exact (hk γ y w).mpr hy
    · exact (hj γ y w).mpr hy
  exact (a.fix (ht (.prod K J) J ⟨hK, hJ⟩ hJ inv)).subLab
    (hJ.sub (fun γ x w hw => (hj γ x w).mpr (h γ x w hw)))

variable (E : PureEffects e)
include E

private theorem check {t : RTm I Γ l p} (pure : Pure t) : Check sg e t := by
  induction t with
  | stoup =>
    intro L M hL _ h
    exact Der.stoup.subLab (hL.sub (fun γ x w hw => Good.ret (h γ x w hw)))
  | top => intro L M _ _ _; cases M; exact .top
  | @fst _ _ _ k _ ih =>
    intro L M hL hM h
    obtain ⟨K, hK, hk⟩ := record (I := I) (k := k) (fun _ _ _ => False) (fun _ _ _ _ => id)
    exact (ih pure L (.prod M K) hL ⟨hM, hK⟩ (by
      rintro γ (x | y) w hw
      · exact h γ x w hw
      · exact ((hk ..).mp hw).elim)).fst
  | @snd _ _ k _ _ ih =>
    intro L M hL hM h
    obtain ⟨K, hK, hk⟩ := record (I := I) (k := k) (fun _ _ _ => False) (fun _ _ _ _ => id)
    exact (ih pure L (.prod K M) hL ⟨hK, hM⟩ (by
      rintro γ (x | y) w hw
      · exact ((hk ..).mp hw).elim
      · exact h γ y w hw)).snd
  | pair _ _ ia ib =>
    intro L M hL hM h
    cases M with
    | prod A B =>
      exact .pair (ia pure.1 L A hL hM.1 (fun γ x => h γ (.inl x)))
        (ib pure.2 L B hL hM.2 (fun γ x => h γ (.inr x)))
  | lam _ ih =>
    intro L M hL hM h
    cases M with
    | arr _ P φ =>
      change φ = .one at hM
      subst φ
      have dr := ih pure L.wk P hL.wk (fun δ w hw => (h δ.1 δ.2 w hw).wk δ.2)
      simpa only [E.one] using dr.lam (L := L)
  | fix _ _ a b => exact check_fix (a pure.1) (b pure.2)
  | app t v ih =>
    intro L P hL h
    obtain ⟨M, hM, hm⟩ := guards L t
    cases M with
    | arr _ Q φ =>
      change φ = .one at hM
      subst φ
      have dt := ih pure L (.arr _ Q .one) hL rfl (fun γ x w hw => (hm γ x w).mp hw)
      exact (dt.app v (Fx.one_le _)).conseq (fun γ w hw => (hm γ (I.val v γ) w).mpr (h γ w hw))
  | let_ v _ ih =>
    intro L P hL h
    apply Der.let_
    rw [E.wk]
    apply ih pure _ _ hL.wk
    rintro ⟨γ, x⟩ w ⟨hw, he⟩
    change x = I.val v γ at he
    subst x
    exact (h γ w hw).wk _
  | letpair v _ ih =>
    intro L P hL h
    apply Der.letpair
    rw [E.wk, E.wk]
    apply ih pure _ _ hL.wk.wk
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨hw, he⟩
    have hh := h γ w hw
    change I.val v γ = (x, y) at he
    simp only [RTm.den, he] at hh
    exact (hh.wk x).wk y
  | case v _ _ ir is' =>
    intro L P hL h
    refine Der.subEffectReg (Der.case ?_ ?_) (E.join P)
    · rw [E.wk]
      apply ir pure.1 _ _ hL.wk
      rintro ⟨γ, x⟩ w ⟨hw, he⟩
      have hh := h γ w hw
      change I.val v γ = Sum.inl x at he
      simp only [RTm.den, he] at hh
      exact hh.wk x
    · rw [E.wk]
      apply is' pure.2 _ _ hL.wk
      rintro ⟨γ, x⟩ w ⟨hw, he⟩
      have hh := h γ w hw
      change I.val v γ = Sum.inr x at he
      simp only [RTm.den, he] at hh
      exact hh.wk x
  | abort v => intro _ _ _ _; exact .abort v
  | @slet _ _ _ c t u it iu =>
    cases c with
    | lab _ =>
      intro L M hL hM h
      obtain ⟨K, hK, hk⟩ := guards L t
      exact (it pure.1 L K hL hK (fun γ x w hw => (hk γ x w).mp hw)).sletLab
        (iu pure.2 K M hK hM (fun γ x w hw => (h γ x w hw).bind (fun y => (hk γ y w).mpr)))
    | reg =>
      intro L P hL h
      obtain ⟨K, hK, hk⟩ := guards L t
      exact (it pure.1 L K hL hK (fun γ x w hw => (hk γ x w).mp hw)).sletReg
        (iu pure.2 K P hK (fun γ w hw => (h γ w hw).bind (fun y => (hk γ y w).mpr)))
  | op | inhale | exhale | observe | new | par => exact False.elim pure

theorem typed_lab {L : LTyR I Γ l} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)}
    (ht : Pure t) (hL : One L) (hM : One M)
    (post : ∀ γ x w, w ∈ M.at γ x → ∀ y, t.den γ x = Tree.ret y → w ∈ L.at γ y) :
    Der sg e (.lab .part L t M) := by
  apply check E ht L M hL hM
  intro γ x w hw
  rcases leaves ht γ x with he | ⟨y, he⟩
  · exact .inl he
  · exact .inr ⟨y, he, post γ x w hw y he⟩

theorem typed_reg {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg}
    (hr : Pure r) (hL : One L)
    (post : ∀ γ w, w ∈ P.sat γ → ∀ y, r.den γ = Tree.ret y → w ∈ L.at γ y) :
    Der sg e (.reg .part L r P e.one) := by
  apply check E hr L P hL
  intro γ w hw
  rcases leaves hr γ with he | ⟨y, he⟩
  · exact .inl he
  · exact .inr ⟨y, he, post γ w hw y he⟩

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
