module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Equation

/-! A nonrecursive loop exposes the two different exit refinements of
the pinned fixSim rule. Its simulation is the total identity. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed embed_ren Grades)
open _root_.SSA.BaseStructure
open ConcurrentSyntax (LabOn)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {E : EffAlg I} {L K : LTyR I Γ l}
  {P : Assn I Γ} {M : LTyR I Γ k}

private def body (t : Lbl S Γ l k) : Lbl S Γ (.prod l k) k := .slet (.fst .stoup) t

private def once (t : Lbl S Γ l k) : Lbl S Γ l k := .fix .stoup (body t)

private theorem reduce (t : Lbl S Γ l k) :
    LabOn (fun c => c ≠ .op_congr) (once t) t := by
  have e : LabOn (fun c => c ≠ .op_congr) (.slet .stoup t) (t.ssubst .stoup) :=
    .slet_beta (by decide) _ _
  rw [LTm.ssubst_stoup] at e
  exact .trans (by decide) (.fix_beta (by decide) _ _)
    (.trans (by decide) (.slet_congr (by decide) (.fst_pair (by decide) _ _) (.refl (by decide) t)) e)

private theorem body_in {t : Lbl S Γ l k} (h : Admits Sg B K (embed I t) M) :
    Admits Sg B (.prod K (M.set .none)) (embed I (body t)) (M.set .none) := by
  intro γ
  rw [entries, set_at]
  exact h γ

private def block (r : Reg S Γ l) : Lbl S Γ l (.arr .unit) := .lam r.wk

private theorem block_in {r : Reg S Γ l} (h : Admits Sg B L (embed I r) P) :
    Admits Sg B L (embed I (block r)) (.arr _ P.wk .none) := by
  intro γ x
  simp only [block, embed, wp, LTm.wk, embed_ren]
  rw [← RTm.wk, wp_wk]
  exact h γ ()

private theorem unwrap (r : Reg S Γ l) :
    LabOn (fun c => c ≠ .op_congr) (.app (block r) .unit) r := by
  have e : LabOn (fun c => c ≠ .op_congr) (.app (block r) .unit)
      (r.wk.subst₁ (Tm.unit (S := S))) := .arr_beta (by decide) _ _
  rwa [LTm.subst₁_wk] at e

variable (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
include g o a

private theorem outside {N : Entry I Γ p} {u v : LTm S Γ l p}
    (eq : LabOn (fun c => c ≠ .op_congr) u v) (h : Admits Sg B L (embed I v) N) :
    Der Sg E (equation E L u v N) :=
  derive g o a eq (fun bad => (bad rfl).elim) (move (.symm (as_full eq)) h)

private theorem tightenLab {t s : Lbl S Γ l k} (eq : LEqv t s)
    (h : Admits Sg B L (embed I t) M) (j : Admits Sg .unit K (embed I t) M) :
    Der Sg E (.eqLab L (embed I t) (embed I s) M) := by
  let N := M.set .none
  have round (v : Lbl S Γ l k) (hv : Admits Sg .unit K (embed I v) M) :
      Der Sg E (.lab .part ((K.prod N).set .one) (embed I (body v)) (N.set .none)) :=
    toDer (typed_lab g o a (fun γ => by rw [set_at]; exact body_in hv γ))
  have endpt (v : Lbl S Γ l k) (hv : Admits Sg B L (embed I v) M) :
      Der Sg E (.lab .part L (embed I (once v)) N) :=
    toDer (typed_lab g o a (move (.symm (as_full (reduce v))) hv))
  have step : LEqv (.slet (.fst (.pair (.fst .stoup) (.snd .stoup))) t) (body s) :=
    .slet_congr (.fst_pair _ _) eq
  have sq := derive g o a (as_on step) (fun _ => .inl rfl)
    (move (.symm step) (body_in (move eq j)))
  have sim : Der Sg E (.eqLab L (embed I (once t)) (embed I (once s)) N) :=
    .fixSim (h := .stoup) (φh := Fx.one) (.inl trivial)
      (round t j) (round s (move eq j)) .stoup (endpt t h) (endpt s (move eq h)) sq
  exact (outside g o a (reduce t) h).symmLab.transLab
    ((Der.effEqLab sim rfl (LTyR.set_set _ _ _)).transLab (outside g o a (reduce s) (move eq h)))

theorem tighten {u v : LTm S Γ l p} {N : Entry I Γ p} (eq : LEqv u v)
    (h : Admits Sg B L (embed I u) N) (j : Admits Sg .unit K (embed I u) N) :
    Der Sg E (equation E L u v N) := by
  cases p with
  | lab _ => exact tightenLab g o a eq h j
  | reg =>
    have e : LEqv (block u) (block v) := .lam_congr (eq.ren Ren.wk)
    have mid := tightenLab g o a e (block_in h) (block_in j)
    have app : Der Sg E (.eqReg L (embed I (.app (block u) .unit)) (embed I (.app (block v) .unit)) N) :=
      .conseqEq (.congApp mid (fun _ => rfl)) (fun _ _ hx => hx)
    exact (outside g o a (unwrap u) h).symmReg.transReg (app.transReg (outside g o a (unwrap v) (move eq h)))

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
