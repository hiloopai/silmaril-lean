module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Represent

/-! Existential parameters for action specifications. The equality rule lacks opFresh. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.BaseStructure

variable {Sg : Specs I} {B : S.Ty} {E : EffAlg I}

abbrev Stable (Sg : Specs I) (E : EffAlg I) := On Sg E (fun c => c ≠ .replace)

variable (Sg : Specs I) (B : S.Ty) {f : S.EOp} (v : Tm S .pure Γ (S.esrc f))
  (C : Assn I (S.etrg f :: Γ))

private abbrev slot (f : S.EOp) : S.Ty := .prod B (Sg.sp f).G

private def ghost (f : S.EOp) : Tm S .pure (slot Sg B f :: Γ) (Sg.sp f).G :=
  .letpair (.var .z) (.var .z)

private def frame : Assn I (slot Sg B f :: Γ) :=
  ⟨fun y => residual Sg B f (I.val v y.1) y.2.2 y.2.1 (fun x => C.sat (y.1, x)),
   fun π y d hd => by
     change π • d ∈ residual Sg B f (I.val v (π • y.1)) _ _ _
     rw [I.val_smul]
     exact residual_perm (C := fun x => C.sat (y.1, x)) (D := fun x => C.sat (π • y.1, x)) π (fun x => C.smul_mem π (y.1, x)) hd⟩

private abbrev shift {A : S.Ty} : Subst Γ (A :: Γ) := Subst.ofRen Ren.wk

private def pre : Assn I (slot Sg B f :: Γ) :=
  (((Sg.sp f).preAt (v.subst shift) (ghost Sg B f))).star (frame Sg B v C)

private def post : Assn I (S.etrg f :: slot Sg B f :: Γ) :=
  (((Sg.sp f).postAt (v.subst shift) (ghost Sg B f))).star (frame Sg B v C).wk

private theorem shifted {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    I.val (v.subst shift) (γ, a) = I.val v γ := by
  rw [I.val_subst, show shift = Subst.wk from rfl, I.substEnv_wk]

private theorem ghost_val (γ : I.env Γ) (z : I.ty B) (g : I.ty (Sg.sp f).G) :
    I.val (ghost Sg B f) (γ, (z, g)) = g := by
  simp only [ghost, Model.val, I.val_var]
  rfl

private theorem pre_in (γ : I.env Γ) :
    action Sg B f (I.val v γ) (fun x => C.sat (γ, x)) ⊆ (pre Sg B v C).ex.sat γ := by
  rintro h ⟨g, z, w, d, hp, hd, j⟩
  refine ⟨(z, g), w, d, ?_, hd, j⟩
  change w ∈ ((Sg.sp f).pre (I.val (v.subst (shift (A := slot Sg B f))) (γ, (z, g))) (I.val (ghost Sg B f) (γ, (z, g))))
  rw [shifted, ghost_val]
  exact hp

private theorem post_out (γ : I.env (S.etrg f :: slot Sg B f :: Γ)) (h)
    (hh : h ∈ (post Sg B v C).sat γ) (fr : Sg.fresh f → h ∈ (Assn.fresh (I := I)).sat γ) :
    h ∈ (C.substS shift.lift).sat γ := by
  rcases γ with ⟨⟨γ, z, g⟩, x⟩
  obtain ⟨w, d, hw, hd, j⟩ := hh
  change w ∈ ((Sg.sp f).post (I.val (v.subst (shift (A := slot Sg B f))) (γ, (z, g))) (I.val (ghost Sg B f) (γ, (z, g))) x) at hw
  rw [shifted, ghost_val] at hw
  change h ∈ C.sat (I.substEnv (shift (A := slot Sg B f)).lift ((γ, (z, g)), x))
  rw [I.substEnv_lift, show shift = Subst.wk from rfl, I.substEnv_wk]
  apply hd x _ w hw h j
  intro hf
  have hs : Disjoint (supp (𝔸 := 𝔸) x) (supp (γ, (z, g))) := fr hf
  rw [supp_prod, supp_prod] at hs
  exact hs.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)

private theorem shift_L {A : S.Ty} (L : LTyR I Γ l) :
    L.substS (shift (A := A)) = L.wk := by rw [shift, LTyR.substS_ofRen, LTyR.wk_eq_ren]

variable {Sg B v C} {L : LTyR I Γ l} {r s : RTm I (S.etrg f :: Γ) l .reg}
  {P : Assn I Γ} {ε : E.E Γ}

theorem type_op (g : EffectSubst E) {μ : Mode}
    (hr : Stable Sg E (.reg μ L.wk r C (E.wk ε)))
    (hp : ∀ γ, P.sat γ ⊆ action Sg B f (I.val v γ) (fun x => C.sat (γ, x))) :
    Stable Sg E (.reg μ L (.op f v r) P (E.seq (E.act f v) ε)) := by
  let σ := shift (Γ := Γ) (A := slot Sg B f)
  have hr' := on_subst g (by decide) (fun _ => by decide) hr σ.lift (fun bad => (bad rfl).elim)
  simp only [BaseStructure.subst, LTyR.substS_wk, σ, shift_L] at hr'
  erw [g.wk] at hr'
  have hu : Stable Sg E (.reg μ L.wk ((RTm.op f v r).wk) (pre Sg B v C)
      (E.wk (E.seq (E.act f v) ε))) := by
    rw [wk_eq_subst, ← g.of_wk, g.seq, g.act]
    by_cases fr : Sg.fresh f
    · exact .opFresh (by decide) _ _ fr (.conseq (by decide) hr' fun γ h hh => post_out Sg B v C γ h hh.1 fun _ => hh.2)
    · exact .op (by decide) _ _ (.conseq (by decide) hr' fun γ h hh => post_out Sg B v C γ h hh fun hf => (fr hf).elim)
  exact .conseq (by decide) (.exReg (by decide) hu) fun γ => (hp γ).trans (pre_in Sg B v C γ)

theorem eq_op (g : EffectSubst E) {v' : Tm S .pure Γ (S.esrc f)}
    (eq : I.ValEq v v') (hr : Stable Sg E (.eqReg L.wk r s C))
    (hp : ∀ γ, P.sat γ ⊆ action Sg .unit f (I.val v γ) (fun x => C.sat (γ, x))) :
    Stable Sg E (.eqReg L (.op f v r) (.op f v' s) P) := by
  let σ := shift (Γ := Γ) (A := slot Sg .unit f)
  have hr' := on_subst g (by decide) (fun _ => by decide) hr σ.lift (fun bad => (bad rfl).elim)
  simp only [BaseStructure.subst, LTyR.substS_wk, σ, shift_L] at hr'
  have hu : Stable Sg E (.eqReg L.wk ((RTm.op f v r).wk) ((RTm.op f v' s).wk)
      (pre Sg .unit v C)) := by
    rw [wk_eq_subst, wk_eq_subst]
    refine .congOp (by decide) _ (subst_valEq eq _) (.conseqEq (by decide) hr' ?_)
    rintro ⟨⟨γ, z, a⟩, x⟩ h ⟨w, d, hw, hd, j⟩
    change w ∈ (Sg.sp f).post (I.val (v.subst σ) (γ, (z, a))) (I.val (ghost Sg .unit f) (γ, (z, a))) x at hw
    rw [shifted, ghost_val] at hw
    change h ∈ C.sat (I.substEnv σ.lift ((γ, (z, a)), x))
    rw [I.substEnv_lift, show σ = Subst.wk from rfl, I.substEnv_wk]
    apply hd x _ w hw h j
    intro _
    change Disjoint _ (supp (𝔸 := 𝔸) (z : PUnit))
    rw [Std.supp_punit]
    exact Finset.disjoint_empty_right _
  exact .conseqEq (by decide) (.exEq (by decide) hu) fun γ => (hp γ).trans (pre_in Sg .unit v C γ)

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
