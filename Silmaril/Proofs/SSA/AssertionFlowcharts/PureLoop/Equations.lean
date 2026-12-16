module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Typing

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I} {l : S.LTy}

variable {L : LTyR I Γ l} {P : Assn I Γ}
    {U : Assn I (B :: Γ)} {V : Assn I (A :: Γ)}

theorem beta {r : RTm I (A :: Γ) l .reg} {s : RTm I Γ l .reg} {x : Tm S .pure Γ A}
    (d : Der sg e (.reg .part L (.app (.lam r) x) P e.one))
    (d' : Der sg e (.reg .part L s P e.one)) (h : r.subst₁ x = s) :
    Control sg e L (.app (.lam r) x) s P := by
  subst s
  exact ⟨_, .arrBeta (d1 := d) (d2 := d')⟩

theorem constant (hj : PureJoin I e) {t : RTm I (A :: Γ) l (.lab (.arr B))}
    {m} (dt : Der sg e (.lab m L.wk t (dest I (A :: Γ) B))) (x : Tm S .pure (A :: Γ) B)
    (Q : Assn I (A :: Γ)) : Der sg e (.lab m L (.lam (.app t x)) (.arr A Q .one)) := by
  have d := (app (ε := e.join e.one e.one) (P := Q) dt x (fun _ _ _ => trivial)).lam (L := L)
  rw [hj] at d
  exact d

theorem fst_pair {s : RTm I Γ l (.lab (.arr B))} {t : RTm I Γ l (.lab (.arr A))}
    (ds : Der sg e (.lab .part L s (.arr B U .one)))
    (dt : Der sg e (.lab .part L t (.arr A V .one))) (x : Tm S .pure Γ B)
    (hp : P.Entails (U.subst x)) :
    Control sg e L (.app (.fst (.pair s t)) x) (.app s x) P :=
  apply_eq ⟨_, .andBeta1 (d1 := (ds.pair dt).fst) (d2 := ds)⟩ x hp

theorem snd_pair {s : RTm I Γ l (.lab (.arr B))} {t : RTm I Γ l (.lab (.arr A))}
    (ds : Der sg e (.lab .part L s (.arr B U .one)))
    (dt : Der sg e (.lab .part L t (.arr A V .one))) (x : Tm S .pure Γ A)
    (hp : P.Entails (V.subst x)) :
    Control sg e L (.app (.snd (.pair s t)) x) (.app t x) P :=
  apply_eq ⟨_, .andBeta2 (d1 := (ds.pair dt).snd) (d2 := dt)⟩ x hp

/-- Eliminate a case whose arms both reduce to one continuation. -/
theorem branches {v : Tm S .pure Γ (.sum B A)}
    {s : RTm I (B :: Γ) l .reg} {t : RTm I (A :: Γ) l .reg}
    (r : RTm I Γ l .reg)
    (h₁ : Control sg e L.wk s r.wk (P.wk.and (.inlTop v)))
    (h₂ : Control sg e L.wk t r.wk (P.wk.and (.inrTop v)))
    (dr : Der sg e (.reg .part L r P e.one))
    (dw : ∀ C (Q : Assn I (C :: Γ)), Q.Entails P.wk → Der sg e (.reg .part L.wk r.wk Q (e.wk e.one)))
    (sl : (r.wk (A := .sum B A)).substTop (.inl (.var .z)) = r.wk)
    (sr : (r.wk (A := .sum B A)).substTop (.inr (.var .z)) = r.wk)
    (sv : (r.wk (A := .sum B A)).subst₁ v = r) :
    Control sg e L (.case v s t) r P := by
  obtain ⟨_, a⟩ := h₁
  obtain ⟨_, b⟩ := h₂
  have hc : Control sg e L (.case v s t) (.case v r.wk r.wk) P :=
    ⟨_, .congCase (h1 := fun _ => rfl) a b⟩
  let u := r.wk (A := .sum B A)
  have d : Der sg e (.reg .part L (.case v (u.substTop (.inl (.var .z)))
      (u.substTop (.inr (.var .z)))) P (e.join e.one e.one)) := by
    rw [sl, sr]
    exact .case (dw _ _ (fun _ _ h => h.1)) (dw _ _ (fun _ _ h => h.1))
  have db : Der sg e (.reg .part L (u.subst₁ v) P e.one) := by rwa [sv]
  have he : Control sg e L (.case v (u.substTop (.inl (.var .z)))
      (u.substTop (.inr (.var .z)))) (u.subst₁ v) P := ⟨_, .sumEta (d1 := d) (d2 := db)⟩
  rw [sl, sr, sv] at he
  exact chain hc he

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
