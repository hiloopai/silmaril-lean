module

public import Silmaril.SSA.AssertionFlowcharts.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.Proofs

open _root_.SSA Ref AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}
    {sg : Specs I} {e : EffAlg I} {P : Assn I Γ}

private theorem ssubst_id {p : S.CTy} (r : RTm I Γ l p) : r.ssubst .stoup = r := by
  induction r <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem jump (v : Tm S .pure Γ A) {m : Mode} :
    Der sg e (.reg m (.arr A .top .one) (.app .stoup v) P e.one) :=
  (Der.app .stoup v (Fx.one_le _)).conseq (fun _ _ _ => trivial)

theorem jump_control {v u : Tm S .pure Γ A} {Q : Assn I (A :: Γ)}
    (hv : P.Entails (Q.subst v))
    (h : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val u γ) :
    ∃ d : Der sg e (.eqReg (.arr A Q .one) (.app .stoup v) (.app .stoup u) P),
      ControlEq d := by
  let j : RTm I (A :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have sub (x : Tm S .pure Γ A) : j.subst₁ x = .app .stoup x := by
    simp only [j, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure]
  have hu : P.Entails (Q.subst u) := by
    intro γ w hw
    change w ∈ Q.sat (γ, I.val u γ)
    rw [← h γ ⟨w, hw⟩]
    exact hv γ hw
  have typed (x : Tm S .pure Γ A) (hx : P.Entails (Q.subst x)) :
      Der sg e (.reg .part (.arr A Q .one) (j.subst₁ x) P e.one) := by
    rw [sub]
    exact (Der.app .stoup x (Fx.one_le _)).conseq hx
  rw [← sub v, ← sub u]
  exact ⟨_, ControlEq.rewrite (h1 := h) (d2 := typed v hv) (d3 := typed u hu)⟩

variable (one : ∀ Δ, e.fx (e.one (Γ := Δ)) = Fx.one)
    {r s : RTm I Γ (.arr A) .reg} {v u : Tm S .pure Γ A}

include one in
theorem normalize (h : ReturnsValue sg e r P v) :
    Repaired sg e (.arr A .top .one) r (.app .stoup v) P := by
  obtain ⟨Q, ε, hr, ro, hv⟩ := h
  let j : RTm I Γ (.arr A) .reg := .app .stoup v
  let L : LTyR I Γ (.arr A) := .arr A .top .one
  let M : LTyR I Γ (.arr A) := .arr A Q .one
  have sub : SubD L M := .arr (fun _ _ _ => trivial) (Fx.le_refl _)
  have hs : Der sg e (.lab .part L .stoup M) := Der.subLab .stoup sub
  have arr (x : Tm S .pure (A :: Γ) A) : Der sg e (.lab .part L (.lam (.app .stoup x)) M) := by
    have ht : Der sg e (.reg .part L.wk (.app .stoup x) Q e.one) := jump x
    simpa only [one] using ht.lam
  have val : ∀ δ : I.env (A :: Γ), (Q.sat δ).Nonempty →
      I.val (v.ren Ren.wk) δ = I.val (.var .z) δ := by
    rintro ⟨γ, a⟩ ⟨w, hw⟩
    rw [I.val_ren, I.renEnv_wk, Model.val.eq_1]
    exact (hv (γ, a) hw).symm
  obtain ⟨d, hd⟩ : ∃ d : Der sg e (.eqReg L.wk j.wk (.app .stoup (.var .z)) Q), ControlEq d :=
    jump_control (fun _ _ _ => trivial) val
  have hj : Der sg e (.lab .part L (.lam j.wk) M) := arr _
  have hl : ∃ d : Der sg e (.eqLab L (.lam j.wk) .stoup M), ControlEq d :=
    ⟨_, (hd.congLam (L := L) (φ := .one)).transLab
      (.arrEta (d1 := arr (.var .z)) (d2 := hs))⟩
  obtain ⟨_, hlabel⟩ := hl
  have ctrl : ∃ d : Der sg e (.eqReg L (.slet (.lam j.wk) r) r P), ControlEq d := by
    have beta : ∃ d : Der sg e (.eqReg L (.slet .stoup r) r P), ControlEq d := by
      have hb : Der sg e (.reg .part L (r.ssubst .stoup) P ε) := by
        rw [ssubst_id]
        exact hr.forgetReg.narrowReg sub
      have he : ∃ d : Der sg e (.eqReg L (.slet .stoup r) (r.ssubst .stoup) P), ControlEq d :=
        ⟨_, ControlEq.stoupBetaReg (d1 := hs.sletReg hr.forgetReg) (d2 := hb)⟩
      rwa [ssubst_id] at he
    obtain ⟨_, hb⟩ := beta
    exact ⟨_, (hlabel.congSletReg (.reflReg (d1 := hr.forgetReg))).transReg hb⟩
  obtain ⟨_, hc⟩ := ctrl
  have erase := WithDiscard.discard (r := j) (dt := hr) (ro := ro)
    (d1 := hj.sletReg hr.forgetReg) (d2 := jump v)
  exact ⟨_, (WithDiscard.control hc.symmReg).trans erase⟩

include one in
theorem complete (sound : ∀ {j : Judg I e}, Der sg e j → j.Valid)
    (hr : ReturnsValue sg e r P v) (hs : ReturnsValue sg e s P u) :
    Repaired sg e (.arr A .top .one) r s P ↔ EqReg (.arr A .top .one) r s P := by
  constructor
  · rintro ⟨d, _⟩
    exact sound d
  · intro eq
    obtain ⟨a, ha⟩ := normalize one hr
    obtain ⟨b, hb⟩ := normalize one hs
    have h : EqReg (.arr A .top .one) (.app .stoup v) (.app .stoup u) P :=
      ⟨(sound a).2.1, (sound b).2.1, (sound a).2.2.symm.trans (eq.2.2.trans (sound b).2.2)⟩
    obtain ⟨_, hh⟩ := jump_control (sg := sg) (e := e) (jumps_iff.mp h).1 (jumps_iff.mp h).2
    exact ⟨_, ha.trans ((WithDiscard.control hh).trans hb.symm)⟩

end Silmaril.SSA.AssertionFlowcharts.Proofs
