module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Equations
public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Variant
import Silmaril.SSA.AssertionFlowcharts.Thms

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I} {l : S.LTy}

/-- The putative solution exits with a value already present in the
environment. It will be bound by existential elimination. -/
abbrev result (I : Model N S W) (Γ : Ctx S) (A B : S.Ty) :
    RTm I (B :: Γ) (.arr B) (.lab (.arr A)) :=
  .lam (.app .stoup (.var (.s .z)))

/-- Under one more variable, the refined exit still tests the
original environment and the argument of the exit. -/
abbrev under (F : Assn I (B :: Γ)) (C : S.Ty) : Assn I (B :: C :: Γ) :=
  F.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)

variable (hj : PureJoin I e) (v : Transition (B :: Γ) A B) (F : Assn I (B :: B :: Γ))

include hj in
private theorem solution (P : Assn I (A :: B :: Γ))
    (hp : ∀ γ a w, w ∈ P.sat (γ, a) → Ends I v γ γ.2 a ∧ w ∈ F.sat (γ, γ.2)) :
    LabEq sg e (.arr B F .one) (result I Γ A B)
      ((realize I (body v)).ssubst (.pair .stoup (result I Γ A B))) P := by
  let L := LTyR.arr B F .one
  let r : RTm I (A :: B :: Γ) (.arr B) .reg := .app .stoup (.var (.s .z))
  let t (C : S.Ty) : RTm I (C :: A :: B :: Γ) (.arr B) (.lab (.arr A)) :=
    .lam (.app .stoup (.var (.s (.s (.s .z)))))
  have post (γ : I.env (A :: B :: Γ)) w (h : w ∈ P.sat γ) : w ∈ F.sat (γ.1, γ.1.2) :=
    (hp γ.1 γ.2 w h).2
  have ht (C) : Der sg e (.lab .part L.wk.wk (t C) (.arr A P.wk.wk .one)) := by
    rw [← hj (A :: C :: A :: B :: Γ)]
    apply Der.lam
    apply app .stoup
    intro δ w h
    change w ∈ F.sat (δ.1.1.1, I.val (.var (.s (.s (.s .z)))) δ)
    simp only [Model.val, Model.var]
    exact post δ.1.1 w h
  have dr : Der sg e (.reg .part L.wk r P e.one) := by
    apply app .stoup
    intro δ w h
    change w ∈ F.sat (δ.1, I.val (.var (.s .z)) δ)
    simp only [Model.val, Model.var]
    exact post δ w h
  have dw (C : S.Ty) (Q : Assn I (C :: A :: B :: Γ)) (hQ : Q.Entails P.wk) (ε) :
      Der sg e (.reg .part L.wk.wk r.wk Q ε) := by
    apply app .stoup
    intro δ w h
    change w ∈ F.sat (δ.1.1, I.val (Tm.ren Ren.wk (.var (.s .z))) δ)
    simp only [Tm.ren, Ren.wk, Model.val, Model.var]
    exact post δ.1 w (hQ δ h)
  have left : Control sg e L.wk.wk (.app (.fst (.pair .stoup (t B))) (.var .z)) r.wk
      (P.wk.and (.inlTop v)) := by
    have pre : (P.wk.and (.inlTop v)).Entails ((under (under F A) B).subst (.var .z)) := by
      rintro ⟨⟨γ, a⟩, y⟩ w ⟨h, he⟩
      change w ∈ F.sat (γ, I.val (Γ := B :: A :: B :: Γ) (.var .z) ((γ, a), y))
      simp only [Model.val, Model.var]
      have hy : y = γ.2 := exit_value (hp γ a w h).1 he
      rw [hy]
      exact (hp γ a w h).2
    apply chain (fst_pair .stoup (ht B) (.var .z) pre)
    apply jump_control pre
    rintro ⟨⟨γ, a⟩, y⟩ ⟨w, h, he⟩
    simpa only [Model.val, Model.var, Tm.ren, Ren.wk] using exit_value (hp γ a w h).1 he
  have right : Control sg e L.wk.wk (.app (.snd (.pair .stoup (t A))) (.var .z)) r.wk
      (P.wk.and (.inrTop v)) := by
    have pre : (P.wk.and (.inrTop v)).Entails (P.wk.wk.subst (.var .z)) :=
      fun _ _ h => h.1
    apply chain (snd_pair .stoup (ht A) (.var .z) pre)
    apply beta (app (ht A) _ pre) (dw A (P.wk.and (.inrTop v)) (fun _ _ h => h.1) _)
    simp only [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure]; rfl
  have dc : Control sg e L.wk
      (.case v (.app (.fst (.pair .stoup (t B))) (.var .z))
        (.app (.snd (.pair .stoup (t A))) (.var .z))) r P := by
    refine branches r left right dr (fun C Q h => dw C Q h _) ?_ ?_ ?_
    all_goals simp only [r, RTm.wk, RTm.ren, RTm.substTop, RTm.subst₁, RTm.subst,
      Tm.ren, Ren.wk, Tm.subst, Subst.cons, Tm.up_pure]; rfl
  obtain ⟨_, h⟩ := dc
  exact ⟨_, h.symmReg.congLam (L := L) (φ := .one)⟩

include hj in
theorem terminating (x : Tm S .pure (B :: Γ) A) (P : Assn I (B :: Γ))
    (hp : ∀ γ w, w ∈ P.sat γ → Ends I v γ γ.2 (I.val x γ) ∧ w ∈ F.sat (γ, γ.2)) :
    Control sg e (.arr B F .one) (realize I (run v x)) (.app .stoup (.var .z)) P := by
  obtain ⟨O, f, ρ, sm, equi, wf, dec⟩ := variant I v
  let Q : Assn I (A :: O :: B :: Γ) := .pure
    (fun δ => δ.1.2 = f (δ.1.1, δ.2) ∧ Ends I v δ.1.1 δ.1.1.2 δ.2)
    (by
      rintro π ⟨⟨γ, n⟩, a⟩ ⟨he, path⟩
      exact ⟨(congrArg (π • ·) he).trans (sm π _).symm, smul_path π path⟩)
  let M := LTyR.arr A (P.wk.wk.and Q) .one
  let L := LTyR.arr B F .one
  let t := realize I (body v)
  let u := result I Γ A B
  have guarded : Der sg e (.lab .part (.prod L.wk (M.lower ρ equi)) t.wk M) := by
    apply body_typed hj (v.ren Ren.wk.lift)
    · rintro ⟨γ, n⟩ a y w ⟨hw, _, path⟩ hy
      rw [I.val_ren, I.renEnv_lift, I.renEnv_wk] at hy
      rw [exit_value path hy]
      exact (hp γ w hw).2
    · rintro ⟨γ, n⟩ a b w ⟨hw, he, path⟩ hb
      rw [I.val_ren, I.renEnv_lift, I.renEnv_wk] at hb
      exact ⟨f (γ, b), he.symm ▸ dec _ _ _ _ path hb, hw, rfl, next path hb⟩
  have typed : Der sg e (.lab .part L (.fix .stoup t) M.ex) := by
    apply Der.fix .stoup
    apply body_typed hj v
    · rintro γ a y w ⟨_, hw, _, path⟩ he
      rw [exit_value path he]
      exact (hp γ w hw).2
    · rintro γ a b w ⟨_, hw, _, path⟩ hb
      exact ⟨f (γ, b), hw, rfl, next path hb⟩
  have eq : ∃ d : Der sg e (.eqLab L u (t.ssubst (.pair .stoup u)) M.ex), ControlEq d := by
    apply solution hj v F
    rintro γ a w ⟨_, hw, _, path⟩
    exact ⟨path, (hp γ w hw).2⟩
  obtain ⟨_, he⟩ := eq
  have unique := he.fixUnique (ρ := ρ) (hρ := equi) (h1 := wf) (d2 := guarded) (d3 := typed)
  have h : Control sg e L (realize I (run v x)) (.app u x) P := by
    apply apply_eq ⟨_, unique.symmLab⟩ x
    exact fun γ w hw => ⟨f (γ, I.val x γ), hw, rfl, (hp γ w hw).1⟩
  apply chain h
  have ht : Der sg e (.lab .part L u (.arr A P.wk .one)) := by
    rw [← hj (A :: B :: Γ)]
    apply Der.lam
    apply app .stoup
    intro δ w h
    change w ∈ F.sat (δ.1, I.val (.var (.s .z)) δ)
    simp only [Model.val, Model.var]
    exact (hp δ.1 w h).2
  have ha : P.Entails (F.subst (.var .z)) := by
    intro γ w hw
    change w ∈ F.sat (γ, I.val (.var .z) γ)
    simp only [Model.val, Model.var]
    exact (hp γ w hw).2
  apply beta (app ht x (fun _ _ h => h)) (app .stoup _ ha)
  simp only [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure]
  rfl

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
