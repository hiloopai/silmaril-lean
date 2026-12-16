module

public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I} {l : S.LTy}

abbrev dest (I : Model N S W) (Γ : Ctx S) (B : S.Ty) : LTyR I Γ (.arr B) :=
  .arr B .top .one

abbrev LabEq (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)
    (t u : RTm I Γ l (.lab (.arr A))) (Q : Assn I (A :: Γ)) :=
  ∃ d : Der sg e (.eqLab L t u (.arr A Q .one)), ControlEq d

theorem app {P : Assn I Γ} {Q : Assn I (A :: Γ)} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab (.arr A))} {m ε}
    (dt : Der sg e (.lab m L t (.arr A Q .one))) (v : Tm S .pure Γ A)
    (hp : P.Entails (Q.subst v)) : Der sg e (.reg m L (.app t v) P ε) :=
  (dt.app v (Fx.one_le _)).conseq hp

theorem apply_eq {P : Assn I Γ} {Q : Assn I (A :: Γ)} {L : LTyR I Γ l}
    {t u : RTm I Γ l (.lab (.arr A))}
    (eq : LabEq sg e L t u Q) (v : Tm S .pure Γ A) (hp : P.Entails (Q.subst v)) :
    Control sg e L (.app t v) (.app u v) P := by
  obtain ⟨_, h⟩ := eq
  exact ⟨_, (h.congApp (v := v) (v' := v) (h2 := fun _ => rfl)).conseqEq (h2 := hp)⟩

theorem chain {P : Assn I Γ} {L : LTyR I Γ l} {r s t : RTm I Γ l .reg}
    (h : Control sg e L r s P) (g : Control sg e L s t P) : Control sg e L r t P := by
  obtain ⟨_, a⟩ := h
  obtain ⟨_, b⟩ := g
  exact ⟨_, a.transReg b⟩

theorem rev {P : Assn I Γ} {L : LTyR I Γ l} {r s : RTm I Γ l .reg}
    (h : Control sg e L r s P) : Control sg e L s r P :=
  ⟨_, h.choose_spec.symmReg⟩

theorem body_typed (hj : PureJoin I e) {F : Assn I (B :: Γ)}
    {Q R : Assn I (A :: Γ)} (v : Transition Γ A B)
    (exit : ∀ γ a y w, w ∈ Q.sat (γ, a) → I.val v (γ, a) = .inl y → w ∈ F.sat (γ, y))
    (step : ∀ γ a b w, w ∈ Q.sat (γ, a) → I.val v (γ, a) = .inr b → w ∈ R.sat (γ, b))
    {m : Mode} :
    Der sg e (.lab m (.prod (.arr B F .one) (.arr A R .one))
      (realize I (body v)) (.arr A Q .one)) := by
  let L := LTyR.prod (.arr B F .one) (.arr A R .one)
  have left : Der sg e (.reg m L.wk.wk (.app (.fst .stoup) (.var .z))
      (Q.wk.and (.inlTop v)) (e.wk (A := B) e.one)) := by
    apply app (.fst .stoup) (.var .z)
    rintro ⟨⟨γ, a⟩, y⟩ w ⟨hq, he⟩
    change w ∈ F.sat (γ, I.val (Γ := B :: A :: Γ) (.var .z) ((γ, a), y))
    simp only [Model.val, Model.var]
    exact exit γ a y w hq he
  have right : Der sg e (.reg m L.wk.wk (.app (.snd .stoup) (.var .z))
      (Q.wk.and (.inrTop v)) (e.wk (A := A) e.one)) := by
    apply app (.snd .stoup) (.var .z)
    rintro ⟨⟨γ, a⟩, b⟩ w ⟨hq, he⟩
    change w ∈ R.sat (γ, I.val (Γ := A :: A :: Γ) (.var .z) ((γ, a), b))
    simp only [Model.val, Model.var]
    exact step γ a b w hq he
  have d := (Der.case (L := L.wk) (P := Q) (ε := e.one) (ε' := e.one) left right).lam (L := L)
  rw [hj] at d
  exact d

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
