module

public import Silmaril.SSA.WriteExcursion.Defs
public import Silmaril.SSA.HavocDerivations.Removal.Thms
public import Silmaril.SSA.ConcurrentSyntax.Thms
public import Silmaril.SSA.HavocDerivations.Response.Thms

/-! # Typing writes and eliminating their unit response

Independent proofs in Neel Krishnaswami’s [concurrent SSA](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
noncomputable section

namespace SSA.WriteExcursion.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
local notation "I" => model A
local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
local notation "sp" => Specs.sp (specs A)
variable {Γ : Ctx sig} {k : sig.LTy}
variable {x y : Key Γ} {u v w : Word Γ} {Q : Assn (model A) Γ}
  {F P : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k} {b : Bool}
  {s t : CTm (thr A) Γ k .reg} {ε : Fx}

/-! ## Changing just the independently owned cell -/

section Basis

theorem closed : CLaw.SubstClosed (eff A) (ax A) := CLaw.substClosed ax_substClosed

theorem determinate (x : Key Γ) (γ : (I).env Γ) :
    (((ptAny (𝔸 := A) x).wk (A := .unit)).fam γ).Determinate := by
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

theorem wk_havoc {B : sig.Ty} (Q : Assn I Γ) (s : CTm T Γ k .reg) :
    (CTm.havoc Q s).wk (A := B) = CTm.havoc Q.wk s.wk := by
  rw [CTm.wk_eq_subst, CTm.subst_havoc, Assn.substS_ofRen, ← Assn.wk_eq_ren, ← CTm.wk_eq_subst]

theorem wk_put {B : sig.Ty} (s : CTm T Γ k .reg) :
    (put y v s).wk (A := B) = put y.wk v.wk s.wk := by
  change CTm.op SEOp.write (.pair y.wk v.wk) (s.wk.ren Ren.wk.lift) = _
  rw [← CTm.subst_ofRen, ← Subst.lift_ofRen, CTm.subst_wk, ← CTm.wk_eq_subst]

theorem forget : (pt (𝔸 := A) y u).Entails (ptAny y) := fun _ _ z => ⟨_, z⟩

theorem drop_value : (F.star (liftA T (pt y u))).Entails (F.star (liftA T (ptAny y))) :=
  star_mono (entails_refl _) (liftA_mono forget)

theorem weaken_start : (start (A := A) x y u v).Entails (known x y v) :=
  star_mono (liftA_mono forget) (entails_refl _)

theorem done_type (P : CAssn T Γ) : D (.reg .part (retTy P) done P Fx.none) :=
  SSA.Std.CDer.exit .part .unit (Fx.le_refl _) (fun _ _ a => a)

theorem wide_type (h : D (.reg .part L s (F.star (liftA T (pt y v))) ε)) :
    D (.reg .part L (put y v s) (F.star (liftA T (ptAny y))) Fx.none) := by
  rw [star_comm] at h ⊢
  have post : D (.reg .part L.wk s.wk
      ((liftA T ((sp SEOp.write).postAt (.pair y v) .unit)).star F.wk) ε) := by
    rw [write_postAt]
    exact h.wk_reg closed _
  have op := CDer.op (𝓔 := eff A) (L := L) (Sg := specs A) (F := F) (ε := ε)
    (f := SEOp.write) .part (.pair y v) .unit post
  rw [write_preAt] at op
  exact .subEffectReg .part op (Fx.le_none _)

theorem wide_eq (h : D (.eqReg b L s t (F.star (liftA T (pt y v))))) :
    D (.eqReg b L (put y v s) (put y v t) (F.star (liftA T (ptAny y)))) := by
  rw [star_comm] at h ⊢
  have post : D (.eqReg b L.wk s.wk t.wk
      ((liftA T ((sp SEOp.write).postAt (.pair y v) .unit)).star F.wk)) := by
    rw [write_postAt]
    exact h.wk_eqReg closed _
  have op := CDer.congOp (Sg := specs A) (L := L) (F := F) (f := SEOp.write) (.pair y v) .unit post
  rwa [write_preAt] at op

theorem put_type (u : Word Γ) (h : D (.reg .part L s (known x y v) ε)) :
    D (.reg .part L (put y v s) (known x y u) Fx.none) :=
  (wide_type h).conseq .part drop_value

theorem put_eq (u : Word Γ) (h : D (.eqReg b L s t (known x y v))) :
    D (.eqReg b L (put y v s) (put y v t) (known x y u)) :=
  (wide_eq h).eqConseq drop_value

theorem reset_type (h : D (.reg .part L s ((liftA T (ptAny x)).star F) ε)) :
    D (.reg .part L (reset x s) ((liftA T (ptAny x)).star F) Fx.none) :=
  .subEffectReg .part (ContextsComparison.UpTo.typing closed (determinate x) h) (Fx.le_none _)

theorem reset_eq (h : D (.eqReg b L s t ((liftA T (ptAny x)).star F))) :
    D (.eqReg b L (reset x s) (reset x t) ((liftA T (ptAny x)).star F)) :=
  ContextsComparison.UpTo.congruence closed (determinate x) h

theorem same (h : D (.reg .part L s (known x y v) ε)) :
    D (.eqReg b L (put y v s) s (known x y v)) := by
  refine .law' (.ax (.writeSame y v s ?_)) (put_type v h) h
  rintro _ _ ⟨a, c, _, hc, j⟩
  exact ⟨c, a, hc, trivial, SepAlg.join_comm j⟩

theorem overwrite (u v : Word Γ) (h : D (.reg .part L s (known x y w) ε)) :
    D (.eqReg b L (put y v (put y w s)) (put y w s) (known x y u)) := by
  have axiomInstance := SSA.Std.ax.writeWrite (L := L) (P := known x y u) y v w s
  change ax A L (CTm.op SEOp.write (.pair y v) (put y.wk w.wk s.wk)) (put y w s) _ at axiomInstance
  rw [← wk_put] at axiomInstance
  exact .law' (.ax axiomInstance) (put_type u (put_type v h)) (put_type u h)

end Basis

/-! ## The unit response under any continuation -/

section Unit

variable {r : CTm (thr A) (.unit :: Γ) k .reg}

theorem sub_type (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (r.subst₁ .unit) F ε) := by
  have hr := h.subst closed ((Subst.id Γ).cons .unit)
  change D (.reg .part (L.wk.substS _) (r.subst₁ .unit) (F.wk.substS _) ε) at hr
  rwa [Assn.substS_wk_cons, Assn.substS_id, LTyR.substS_wk_cons, LTyR.substS_id] at hr

theorem sub_eq (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg b L.wk r (r.subst₁ .unit).wk F.wk) := by
  let shift := r.ren (Ren.wk (A := .unit)).lift
  have hz : shift.subst₁ (.var .z) = r := by
    dsimp only [shift, CTm.subst₁]
    rw [← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
    have id : (Subst.ofRen (Ren.wk (A := .unit) (Γ := Γ))).cons (.var .z) = Subst.id (.unit :: Γ) := by
      funext B y
      cases y <;> rfl
    rw [id, ConcurrentSyntax.subst_id]
  have hu : shift.subst₁ Tm.unit.wk = (r.subst₁ .unit).wk := by
    dsimp only [shift]
    rw [CTm.wk_eq_subst, CTm.subst_subst₁, ← CTm.subst_ofRen, ← Subst.lift_ofRen, Tm.subst_ofRen]
  have t := (sub_type h).wk_reg closed .unit
  have e := CDer.rewrite (b := b) (v := .var .z) (w := Tm.unit.wk) shift (fun _ _ => rfl)
    (hz.symm ▸ h) (hu.symm ▸ t)
  rwa [hu, hz] at e

theorem narrow (u : Word Γ) :
    (input Q (pt y u) F).Entails (input Q ((sp SEOp.write).preAt (.pair y v) .unit) F) := by
  rw [write_preAt]
  exact star_mono (entails_refl _) (star_mono (liftA_mono forget) (entails_refl _))

theorem normalized (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q (pt y v) F).wk ε)) (m : Placement) (u : Word Γ) :
    D (.eqReg b L (m.region Q .write (.pair y v) r)
      (m.region Q .write (.pair y v) (r.subst₁ .unit).wk) (input Q (pt y u) F)) := by
  have eq : D (.eqReg b L.wk r (r.subst₁ .unit).wk
      (input Q.wk ((sp SEOp.write).postAt (.pair y v) .unit) F.wk)) := by
    rw [write_postAt]
    exact sub_eq h
  exact (placement_congr (F := F) (e := .unit) (f := .write) (v := .pair y v) m hd eq).eqConseq (narrow u)

theorem from_cell (h : Q.Entails (ptAny x)) (γ : (I).env Γ) :
    ((Q.wk (A := .unit)).fam γ).Determinate := by
  rintro _ _ _ _ _ ⟨⟩ ⟨⟩ j j' hp hp'
  exact determinate x γ j j' (h γ hp) (h γ hp')

end Unit

end SSA.WriteExcursion.Proofs
