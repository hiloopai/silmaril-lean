module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Equations
public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Paths

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I} {l : S.LTy}

/-- Forget the loop state and go to the sole state of a back edge. -/
abbrev collapse (I : Model N S W) (Γ : Ctx S) (A : S.Ty) :
    RTm I Γ (.arr .unit) (.lab (.arr A)) :=
  .lam (.app .stoup .unit)

variable (hj : PureJoin I e) (v : Transition Γ A B) (F : Assn I (B :: Γ))

include hj in
private theorem square (Q : Assn I (A :: Γ))
    (hq : ∀ γ a w, w ∈ Q.sat (γ, a) → ¬ ∃ y, Ends I v γ y a) :
    LabEq sg e (.prod (.arr B F .one) (dest I Γ .unit))
      ((realize I (body v)).ssubst (.pair (.fst .stoup) ((collapse I Γ A).ssubst (.snd .stoup))))
      ((collapse I Γ A).ssubst (.snd .stoup)) Q := by
  let L := LTyR.prod (.arr B F .one) (dest I Γ .unit)
  let r : RTm I (A :: Γ) (.prod (.arr B) (.arr .unit)) .reg := .app (.snd .stoup) .unit
  let t (C : S.Ty) : RTm I (C :: A :: Γ) (.prod (.arr B) (.arr .unit)) (.lab (.arr A)) :=
    .lam (.app (.snd .stoup) .unit)
  have left : Control sg e L.wk.wk (.app (.fst (.pair (.fst .stoup) (t B))) (.var .z)) r.wk
      (Q.wk.and (.inlTop v)) := by
    have empty : (Q.wk.and (.inlTop v)).Entails .bot := by
      rintro ⟨⟨γ, a⟩, y⟩ w ⟨h, he⟩
      exact hq γ a w h ⟨y, .exit he⟩
    exact ⟨_, ControlEq.botEq.conseqEq (h2 := empty)⟩
  have right : Control sg e L.wk.wk (.app (.snd (.pair (.fst .stoup) (t A))) (.var .z)) r.wk
      (Q.wk.and (.inrTop v)) := by
    have ht : Der sg e (.lab .part L.wk.wk (t A) (dest I _ A)) :=
      constant hj (.snd .stoup) .unit .top
    apply chain (snd_pair (.fst .stoup) ht (.var .z) (fun _ _ _ => trivial))
    apply beta (app ht _ (fun _ _ _ => trivial)) (app (.snd .stoup) .unit (fun _ _ _ => trivial))
    rfl
  have dc : Control sg e L.wk
      (.case v (.app (.fst (.pair (.fst .stoup) (t B))) (.var .z))
        (.app (.snd (.pair (.fst .stoup) (t A))) (.var .z))) r Q := by
    refine branches r left right ?_ ?_ ?_ ?_ ?_
    · exact app (.snd .stoup) .unit (fun _ _ _ => trivial)
    · intro C P _; exact app (.snd .stoup) .unit (fun _ _ _ => trivial)
    all_goals rfl
  obtain ⟨_, h⟩ := dc
  exact ⟨_, h.congLam (L := L) (φ := .one)⟩

include hj in
theorem divergent (x : Tm S .pure Γ A) (P : Assn I Γ)
    (hp : ∀ γ w, w ∈ P.sat γ → ¬ ∃ y, Ends I v γ y (I.val x γ)) :
    Control sg e (.arr B F .one) (realize I (run v x)) (realize I (forever Γ B)) P := by
  let Q : Assn I (A :: Γ) := neg (.pure (fun δ => ∃ y, Ends I v δ.1 y δ.2)
    (fun π _ ⟨y, p⟩ => ⟨π • y, smul_path π p⟩))
  let L := LTyR.arr B F .one
  let M := LTyR.arr A Q .one
  let U := dest I Γ .unit
  let t := realize I (body v)
  let b : RTm I Γ (.prod (.arr B) (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
  let h := collapse I Γ A
  have dt : Der sg e (.lab .tot (.prod L M) t M) := by
    apply body_typed hj
    · exact fun _ _ y _ no he => (no ⟨y, .exit he⟩).elim
    · exact fun _ _ _ _ no he ⟨y, path⟩ => no ⟨y, .step he path⟩
  have db : Der sg e (.lab .tot (.prod L U) b U) := .snd .stoup
  have dh : Der sg e (.lab .tot U h M) := constant hj .stoup .unit Q
  have d₁ : Der sg e (.lab .part L (.fix .stoup t) M) := .fix .stoup dt.forgetLab
  have ds : Der sg e (.lab .part L.wk (.fix .stoup (.snd .stoup)) (dest I (A :: Γ) .unit)) :=
    .fix .stoup (.snd .stoup)
  have d₂ : Der sg e (.lab .part L (h.ssubst (.fix .stoup b)) M) := constant hj ds .unit Q
  obtain ⟨_, he⟩ := square (sg := sg) hj v F Q (fun _ _ _ n => n)
  have sim := he.fixSim (K := L) (M := M) (M' := U) (s := .stoup) (t := t) (t' := b) (h := h)
    (φ := .one) (φ' := .one) (φh := .one) (h1 := .inl trivial)
    (d2 := dt) (d3 := db) (d4 := dh) (d5 := d₁) (d6 := d₂)
  have eq : Control sg e L (realize I (run v x)) (.app (h.ssubst (.fix .stoup b)) x) P :=
    apply_eq ⟨_, sim⟩ x hp
  apply chain eq
  apply beta (app d₂ x hp) (app (.fix .stoup db.forgetLab) .unit (fun _ _ _ => trivial))
  rfl

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
