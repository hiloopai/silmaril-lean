module

public import Silmaril.Proofs.SSA.RestrictiveExits.Represent
public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

abbrev empty (T : ThrModel I) : CAx T := fun _ _ _ _ => False

variable (Sg : Specs I) (B : S.Ty) {f : S.EOp} (v : Tm S .pure Γ (S.esrc f))
  (C : CAssn T (S.etrg f :: Γ))

private abbrev slot (f : S.EOp) : S.Ty := .prod B (Sg.sp f).G

private def ghost (f : S.EOp) : Tm S .pure (slot Sg B f :: Γ) (Sg.sp f).G :=
  .letpair (.var .z) (.var .z)

private def frame : CAssn T (slot Sg B f :: Γ) :=
  ⟨fun y => residual Sg B f (I.val v y.1) y.2.2 y.2.1 (fun x => C.sat (y.1, x)),
   fun π y d hd => by
     change π • d ∈ residual Sg B f (I.val v (π • y.1)) _ _ _
     rw [I.val_smul]
     exact residual_perm (C := fun x => C.sat (y.1, x)) (D := fun x => C.sat (π • y.1, x)) π (fun x => C.smul_mem π (y.1, x)) hd⟩

private abbrev shift {A : S.Ty} : Subst Γ (A :: Γ) := Subst.ofRen Ren.wk

private def pre : CAssn T (slot Sg B f :: Γ) :=
  (liftA T ((Sg.sp f).preAt (v.subst shift) (ghost Sg B f))).star (frame Sg B v C)

private def post : CAssn T (S.etrg f :: slot Sg B f :: Γ) :=
  (liftA T ((Sg.sp f).postAt (v.subst shift) (ghost Sg B f))).star (frame Sg B v C).wk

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
  change w ∈ liftS ((Sg.sp f).pre (I.val (v.subst (shift (A := slot Sg B f))) (γ, (z, g))) (I.val (ghost Sg B f) (γ, (z, g))))
  rw [shifted, ghost_val]
  exact hp

private theorem post_out (γ : I.env (S.etrg f :: slot Sg B f :: Γ)) (h)
    (hh : h ∈ (post Sg B v C).sat γ) (fr : Sg.fresh f → h ∈ (Assn.fresh (I := T.parts)).sat γ) :
    h ∈ (C.substS shift.lift).sat γ := by
  rcases γ with ⟨⟨γ, z, g⟩, x⟩
  obtain ⟨w, d, hw, hd, j⟩ := hh
  change w ∈ liftS ((Sg.sp f).post (I.val (v.subst (shift (A := slot Sg B f))) (γ, (z, g))) (I.val (ghost Sg B f) (γ, (z, g))) x) at hw
  rw [shifted, ghost_val] at hw
  change h ∈ C.sat (T.parts.substEnv (shift (A := slot Sg B f)).lift ((γ, (z, g)), x))
  rw [T.parts.substEnv_lift, show shift = Subst.wk from rfl, T.parts.substEnv_wk]
  apply hd x _ w hw h j
  intro hf
  have hs : Disjoint (supp (𝔸 := 𝔸) x) (supp (γ, (z, g))) := fr hf
  rw [supp_prod, supp_prod] at hs
  exact hs.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)

private theorem shift_L {A : S.Ty} (L : LTyR T.parts Γ l) :
    L.substS (shift (A := A)) = L.wk := by rw [shift, LTyR.substS_ofRen, LTyR.wk_eq_ren]

variable {Sg B v C} {L : LTyR T.parts Γ l} {r s : CTm T (S.etrg f :: Γ) l .reg}
  {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem type_op (hr : CDer Sg 𝓔 (empty T) (.reg .part L.wk r C (𝓔.wk ε)))
    (hp : ∀ γ, P.sat γ ⊆ action Sg B f (I.val v γ) (fun x => C.sat (γ, x))) :
    CDer Sg 𝓔 (empty T) (.reg .part L (.op f v r) P (𝓔.seq (𝓔.actAny f) ε)) := by
  let σ := shift (Γ := Γ) (A := slot Sg B f)
  have hr' := hr.subst' (by exact fun _ hf => hf.elim) σ.lift
  simp only [CJudg.subst, LTyR.substS_wk, CEffAlg.subst_wk, σ, shift_L] at hr'
  have hu : CDer Sg 𝓔 (empty T) (.reg .part L.wk ((CTm.op f v r).wk) (pre Sg B v C)
      (𝓔.wk (𝓔.seq (𝓔.act f v) ε))) := by
    rw [CTm.wk_eq_subst, 𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_act]
    by_cases fr : Sg.fresh f
    · exact .opFresh _ _ _ fr (.conseq _ hr' fun γ h hh => post_out Sg B v C γ h hh.1 fun _ => hh.2)
    · exact .op _ _ _ (.conseq _ hr' fun γ h hh => post_out Sg B v C γ h hh fun hf => (fr hf).elim)
  exact .subEffectReg _ (.conseq _ (.exReg _ hu) fun γ => (hp γ).trans (pre_in Sg B v C γ))
    (𝓔.seq_mono (𝓔.act_le_any P f v) (𝓔.le_refl _ _))

theorem eq_op (hr : CDer Sg 𝓔 (empty T) (.eqReg b L.wk r s C))
    (hp : ∀ γ, P.sat γ ⊆ action Sg B f (I.val v γ) (fun x => C.sat (γ, x))) :
    CDer Sg 𝓔 (empty T) (.eqReg b L (.op f v r) (.op f v s) P) := by
  let σ := shift (Γ := Γ) (A := slot Sg B f)
  have hr' := hr.subst' (by exact fun _ hf => hf.elim) σ.lift
  simp only [CJudg.subst, LTyR.substS_wk, σ, shift_L] at hr'
  have hu : CDer Sg 𝓔 (empty T) (.eqReg b L.wk ((CTm.op f v r).wk) ((CTm.op f v s).wk)
      (pre Sg B v C)) := by
    rw [CTm.wk_eq_subst, CTm.wk_eq_subst]
    by_cases fr : Sg.fresh f
    · exact .congOpFresh _ _ fr (.eqConseq hr' fun γ h hh => post_out Sg B v C γ h hh.1 fun _ => hh.2)
    · exact .congOp _ _ (.eqConseq hr' fun γ h hh => post_out Sg B v C γ h hh fun hf => (fr hf).elim)
  exact .eqConseq (.eqEx hu) fun γ => (hp γ).trans (pre_in Sg B v C γ)

end Silmaril.SSA.RestrictiveExits.Proofs
