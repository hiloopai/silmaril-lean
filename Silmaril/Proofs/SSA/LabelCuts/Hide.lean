module

public import Silmaril.Proofs.SSA.LabelCuts.Image
import Silmaril.SSA.RecordSaturation.Pure.Thms
import Silmaril.SSA.RecordSaturation.Names.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Compose at the reached interface after hiding. The typing of a pure
body can be recovered from its silent returns, including recursive calls. -/

public section
namespace SSA.LabelCuts.Proofs
open Ref SSA.Std Nom SepAlg BasePreservation.Escape RecordDerivations
open Silmaril.SSA.AssertionFlowcharts.Nested (Pure PureEffects typed_lab)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy} {Y : sig.Ty}
    {f : Form} {L : LTyR (model N) Γ l} {B : LTyR (model N) (Y :: Γ) j}
    {K : LTyR (model N) (Y :: Γ) k} {r s : RTm (model N) Γ (f.target k j) (.lab j)}
    {t u : RTm (model N) Γ l (.lab k)} {D : Site.J N → Prop}

private theorem effects : PureEffects (HeapTypicality.effects N) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩⟩

private theorem retype {P : LTyR (model N) Γ j} {V : LTyR (model N) Γ l}
    {v : RTm (model N) Γ l (.lab j)} (p : Pure v)
    (h : ∀ γ x w, w ∈ P.at γ x → ∀ z, v.den γ x = Tree.ret z → w ∈ V.at γ z) :
    Proven (.lab .part (V.set .one) v (P.set .none)) := by
  have g := (typed_lab (sg := specs N) effects p V P h).subLab (SubD.set_none _)
  rwa [LTyR.set_set] at g

private theorem hidden_agree (a : AgreeLab r.wk s.wk B) : AgreeLab r s B.ex := by
  intro γ x w hw g v h
  rw [LTyR.at_ex] at hw
  obtain ⟨y, h'⟩ := hw
  have e := a (γ, y) x w h' g v h
  rwa [RTm.den_wk, RTm.den_wk] at e

private theorem reached {J : LTyR (model N) (Y :: Γ) k}
    (h : ∀ γ z w, Returns f B r.wk γ z w → w ∈ K.at γ z)
    (d : TypLab (f.ports J B) r.wk B) :
    ∀ γ x w, w ∈ B.ex.at γ x → ∀ z, r.den γ x = Tree.ret z → w ∈ (f.ports K.ex B.ex).at γ z := by
  intro γ x w hw z e
  rw [LTyR.at_ex] at hw
  obtain ⟨y, hy⟩ := hw
  rw [← RTm.den_wk r γ y] at e
  have external (v : (model N).lab k) (ev : z = f.reply (j := j) v) : w ∈ K.ex.at γ v := by
    rw [LTyR.at_ex]
    exact ⟨y, h (γ, y) v w ⟨x, hy, ev ▸ e⟩⟩
  cases f with
  | bind => exact external z rfl
  | loop =>
    cases z with
    | inl v => exact external v rfl
    | inr v =>
      change w ∈ B.ex.at γ v
      rw [LTyR.at_ex]
      exact ⟨y, returned d hy e⟩

private theorem bodies (c : Chain f D L.wk B t.wk r.wk u.wk s.wk)
    (p : Pure r) (q : Pure s) (h : ∀ γ z w, Returns f B r.wk γ z w → w ∈ K.at γ z) :
    Proven (.eqLab (f.ports K.ex B.ex) r s B.ex) := by
  let V := f.ports K.ex B.ex
  have g := hidden_agree (agree c)
  obtain ⟨J, d⟩ := first c
  have a : Proven (.lab .part (V.set .one) r (B.ex.set .none)) := retype p (reached h d)
  have sem : TypLab (V.set .one) r B.ex := (eqLab_iff.mp (sound ((Der.reflLab a).effEqLab rfl
    (LTyR.set_set ..) : Proven (.eqLab (V.set .one) r r B.ex)))).1
  have b : Proven (.lab .part (V.set .one) s (B.ex.set .none)) := retype q (by
    intro γ x w hw z e
    have ok : TypLab (V.set .one) s B.ex := fun δ i => (sem δ i).of_agree (g δ i)
    rw [← LTyR.at_set V Fx.one]
    exact returned ok hw e)
  exact (RecordSaturation.pure_complete effects p q a b g).equation.effEqLab (LTyR.set_set ..) rfl

private theorem hidden_set (K : LTyR (model N) (Y :: Γ) k) :
    (K.set .none).ex = K.ex.set .none := by
  induction K <;> simp only [LTyR.set, LTyR.ex, *]

theorem record (c : Chain f (Outer RecordRule) L.wk B t.wk r.wk u.wk s.wk)
    (p : Pure r) (q : Pure s) : Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) := by
  obtain ⟨K, h⟩ := image B r.wk
  have d := handlers c (fun a b => Outer.step (.subEq a b) trivial)
    (fun a b => Outer.step (.transLab a b) trivial) (fun γ z w => (h γ z w).mp) (.refl _ _)
  exact congruent ((hidden_set K ▸ ex_record d).effEqLab rfl (LTyR.set_set ..))
    (bodies c p q (fun γ z w => (h γ z w).mpr))

-- The one-arrow visible-input theorem extends to products by projection.
private theorem visible (d : Proven (.eqLab L.wk t.wk u.wk K))
    (vis : ∀ γ z w, w ∈ K.at γ z → supp (𝔸 := N) z ⊆ supp γ) :
    Proven (.eqLab L t u K.ex) := by
  induction K with
  | top =>
    obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
    exact (Der.topEta a.exLab .top).transLab (Der.topEta b.exLab .top).symmLab
  | arr A P φ =>
    obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
    refine (RecordSaturation.ex_of_visible ⟨a, b, d⟩ ?_).equation
    rintro ⟨γ, z⟩ w ⟨y, hw⟩
    exact ⟨w, emp, ⟨y, hw, vis (γ, y) z w hw⟩, trivial, join_emp w⟩
  | prod M V i n =>
    obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
    refine BaseRecordEquality.record_ext (hidden_set (M.prod V) ▸ a.exLab)
      (hidden_set (M.prod V) ▸ b.exLab) (i d.congFst ?_) (n d.congSnd ?_)
    · intro γ z w hw
      simpa only [Res.supp_inl] using vis γ (.inl z) w hw
    · intro γ z w hw
      simpa only [Res.supp_inr] using vis γ (.inr z) w hw

theorem hide (c : Chain f Proven L.wk B t.wk r.wk u.wk s.wk) (p : Pure r) (q : Pure s)
    (v : ∀ γ z w, Returns f B r.wk γ z w → supp (𝔸 := N) z ⊆ supp γ) :
    Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) := by
  obtain ⟨K, h⟩ := image B r.wk
  have d := handlers c Der.subEq Der.transLab (fun γ z w => (h γ z w).mp) (.refl _ _)
  have e : Proven (.eqLab L.wk t.wk u.wk K) := d.effEqLab rfl (LTyR.set_set ..)
  exact congruent (visible e (fun γ z w hw => v γ z w ((h γ z w).mp hw)))
    (bodies c p q (fun γ z w => (h γ z w).mpr))

end SSA.LabelCuts.Proofs
