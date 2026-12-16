module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Simulation
public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Unique
import Silmaril.Proofs.SSA.AssertionFlowcharts.RulesFix

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I} {l : S.LTy}

variable {C : S.Ty} {v : Transition Γ A B} {u : Transition Γ C B}
    {x : Tm S .pure Γ A} {z : Tm S .pure Γ C} {P : Assn I Γ} {F : Assn I (B :: Γ)}

private theorem weaken {γ : I.env Γ} {y : I.ty B} {a : I.ty A} (h : Ends I v γ y a) :
    Ends I (v.ren (Ren.wk (A := B)).lift) (γ, y) y a := by
  induction h with
  | exit h => exact .exit (by rwa [I.val_ren, I.renEnv_lift, I.renEnv_wk])
  | step h _ ih => exact .step (by rwa [I.val_ren, I.renEnv_lift, I.renEnv_wk]) ih

private theorem saved (hj : PureJoin I e) (Q : Assn I (B :: Γ))
    (hq : ∀ γ y w, w ∈ Q.sat (γ, y) → Ends I v γ y (I.val x γ) ∧ w ∈ F.sat (γ, y)) :
    Control sg e (LTyR.arr B F .one).wk (realize I (run v x)).wk (.app .stoup (.var .z)) Q := by
  apply terminating hj (v.ren Ren.wk.lift) (under F B) (x.ren Ren.wk)
  rintro ⟨γ, y⟩ w hw
  rw [I.val_ren, I.renEnv_wk]
  exact ⟨weaken (hq γ y w hw).1, (hq γ y w hw).2⟩

theorem derive (hj : PureJoin I e) {φ : Fx}
    (post : ∀ γ y w, w ∈ P.sat γ → Ends I v γ y (I.val x γ) → w ∈ F.sat (γ, y))
    (eq : ∀ γ, (P.sat γ).Nonempty → ∀ y, Ends I v γ y (I.val x γ) ↔ Ends I u γ y (I.val z γ)) :
    Control sg e (.arr B F φ) (realize I (run v x)) (realize I (run u z)) P := by
  let Y : Assn I (B :: Γ) := .pure (fun δ => Ends I v δ.1 δ.2 (I.val x δ.1)) (by
    rintro π ⟨γ, y⟩ h
    change Ends I v (π • γ) (π • y) (I.val x (π • γ))
    rw [I.val_smul]
    exact smul_path π h)
  let Q := P.wk.and Y
  let R := P.and (neg Y.ex)
  let r := realize I (run v x)
  let s := realize I (run u z)
  let L := LTyR.arr B F .one
  have onExit : Control sg e L r s Q.ex := by
    have a := saved (sg := sg) (F := F) (v := v) (x := x) hj Q
      (fun γ y w h => ⟨h.2, post γ y w h.1 h.2⟩)
    have b := saved (sg := sg) (F := F) (v := u) (x := z) hj Q
      (fun γ y w h => ⟨(eq γ ⟨w, h.1⟩ y).mp h.2, post γ y w h.1 h.2⟩)
    obtain ⟨_, he⟩ := chain a (rev b)
    exact ⟨_, he.exEq (L := L) (r := r) (r' := s)⟩
  have onLoop : Control sg e L r s R := by
    have a := divergent (sg := sg) hj v F x R (fun _ _ h => h.2)
    have b := divergent (sg := sg) hj u F z R
      (fun γ w h ⟨y, p⟩ => h.2 ⟨y, (eq γ ⟨w, h.1⟩ y).mpr p⟩)
    exact chain a (rev b)
  obtain ⟨_, ha⟩ := onExit
  obtain ⟨_, hb⟩ := onLoop
  have cover : P.Entails (Q.ex.or R) := by
    intro γ w hw
    by_cases h : ∃ y, Ends I v γ y (I.val x γ)
    · obtain ⟨y, hh⟩ := h
      exact .inl ⟨y, hw, hh⟩
    · exact .inr ⟨hw, h⟩
  have one : Control sg e L r s P := ⟨_, (ha.orEq hb).conseqEq (h2 := cover)⟩
  obtain ⟨d, he⟩ := one
  exact ⟨_, he.effEq (d1 := d) (L' := .arr B F φ) (h2 := rfl)⟩

theorem post_of_valid {φ : Fx}
    (h : TypReg (.arr B F φ) (realize I (run v x)) P) {γ y w}
    (hw : w ∈ P.sat γ) (hy : Ends I v γ y (I.val x γ)) : w ∈ F.sat (γ, y) :=
  AssertionFlowcharts.Proofs.ret_post (h γ) hw (den_ret hy)

private theorem safe {φ : Fx}
    (post : ∀ γ y w, w ∈ P.sat γ → Ends I v γ y (I.val x γ) → w ∈ F.sat (γ, y)) :
    ValidReg .part (.arr B F φ) (realize I (run v x)) P .none := by
  apply validReg_none_iff.mpr
  intro γ
  by_cases h : ∃ y, Ends I v γ y (I.val x γ)
  · obtain ⟨y, hy⟩ := h
    rw [den_ret hy]
    exact Machine.Triple.ret (LTyR.supports_post _ γ) (fun w hw => post γ y w hw hy)
  · rw [den_bot h]
    exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ ex => (I.M.not_exits_bot ex).elim⟩

theorem valid_iff {φ : Fx} :
    EqReg (.arr B F φ) (realize I (run v x)) (realize I (run u z)) P ↔
      (∀ γ y w, w ∈ P.sat γ → Ends I v γ y (I.val x γ) → w ∈ F.sat (γ, y)) ∧
      (∀ γ, (P.sat γ).Nonempty → ∀ y, Ends I v γ y (I.val x γ) ↔ Ends I u γ y (I.val z γ)) := by
  constructor
  · intro h
    exact ⟨fun _ _ _ => post_of_valid h.1.typ,
      fun _ hp _ => ⟨reflects h.2.2 hp, reflects h.2.2.symm hp⟩⟩
  · rintro ⟨post, eq⟩
    refine ⟨safe post, safe (fun γ y w hw hh => post γ y w hw ((eq γ ⟨w, hw⟩ y).mpr hh)), ?_⟩
    intro γ w hw _ _ _
    by_cases h : ∃ y, Ends I v γ y (I.val x γ)
    · obtain ⟨y, hh⟩ := h
      rw [den_ret hh, den_ret ((eq γ ⟨w, hw⟩ y).mp hh)]
    · have h' : ¬ ∃ y, Ends I u γ y (I.val z γ) :=
        fun ⟨y, p⟩ => h ⟨y, (eq γ ⟨w, hw⟩ y).mpr p⟩
      rw [den_bot h, den_bot h']

theorem complete (hj : PureJoin I e) {L : LTyR I Γ (.arr B)}
    (h : EqReg L (realize I (run v x)) (realize I (run u z)) P) :
    Control sg e L (realize I (run v x)) (realize I (run u z)) P := by
  cases L
  obtain ⟨post, eq⟩ := valid_iff.mp h
  exact derive hj post eq

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
