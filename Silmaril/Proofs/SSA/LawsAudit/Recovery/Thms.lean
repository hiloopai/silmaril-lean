module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.ResourceLaws.Write.Thms

/-!
# Deriving heap equations from ghost equations

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§4.8. See `NOTICES/KrishnaswamiSSA`. Adapted from Silmaril's
`RuleCorrespondence.Recovery` for the base calculus. The region law table is
a parameter so the two derived laws need not be generators.
-/

public section

namespace SSA.LawsAudit.Recovery.Proofs

open Ref Nom SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸)
local notation "LocT" => Ty.base SBase.loc
local notation "ValT" => Ty.base SBase.val

variable {Ax : CAx (thr 𝔸)} {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ LocT} {v : Tm sig .pure Γ ValT} {b : Bool}
  {r : CTm (thr 𝔸) Γ k .reg} {ε δ φ : Fx}

/-- Read a known value using one read/observe instance and the ghost
observation law. The three partial typings may have different grades. -/
theorem read_via_observe {s : CTm T (ValT :: Γ) k .reg}
    (inst : Ax L (.op SEOp.read l s) (.observe ValT (pt l.wk (.var .z)) s) F)
    (owned : F.Entails ((liftA T (pt l v)).star .top))
    (hd : D Ax (.reg .part L (.op SEOp.read l s) F ε))
    (ho : D Ax (.reg .part L (.observe ValT (pt l.wk (.var .z)) s) F δ))
    (hc : D Ax (.reg .part L (s.subst₁ v) F φ)) :
    D Ax (.eqReg b L (.op SEOp.read l s) (s.subst₁ v) F) := by
  refine (CDer.law' (.ax inst) hd ho).transReg (.law' (.observe v s ?_ ?_) ho hc)
  · intro γ
    rw [fam_pt_val]
    exact ptValF_functional _
  · have eq : (pt (𝔸 := 𝔸) l.wk (.var .z)).subst v = pt l v := by
      ext γ w
      change w ∈ ((pt l.wk (.var .z)).fam γ).sat ((model 𝔸).val v γ) ↔ _
      rw [fam_pt_val]
      rfl
    rwa [eq]

private theorem det_any (l : Tm sig .pure Γ LocT) :
    ∀ γ, (((ptAny (𝔸 := 𝔸) l).wk (A := .unit)).fam γ).Determinate := by
  intro γ
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

private theorem det_cell (l : Tm sig .pure Γ LocT) (v : Tm sig .pure Γ ValT) :
    ∀ γ, (((pt (𝔸 := 𝔸) l v).wk (A := .unit)).fam γ).Determinate := by
  intro γ _ _ _ _ _ _ _ h1 h2 x y
  exact det_any l γ h1 h2 ⟨_, x⟩ ⟨_, y⟩

private theorem weaken_exhale (r : CTm T Γ k .reg) (U : Assn (model 𝔸) Γ) :
    (CTm.exhale .unit U.wk r.wk).wk (A := .unit) = .exhale .unit U.wk.wk r.wk.wk := by
  rw [CTm.wk_eq_subst, CTm.subst, CTm.subst_wk, Assn.substS_wk, Assn.substS_ofRen,
    ← Assn.wk_eq_ren, ← CTm.wk_eq_subst]

private theorem exhale_typed (cl : CLaw.SubstClosed (eff 𝔸) Ax) (A : Assn (model 𝔸) Γ)
    (hd : ∀ γ, ((A.wk (A := .unit)).fam γ).Determinate) (hr : D Ax (.reg .part L r F ε)) :
    D Ax (.reg .part L (.exhale .unit A.wk r.wk) ((liftA T A).star F) (Fx.detNb.both ε)) := by
  exact CDer.exhale (𝓔 := eff 𝔸) .part .unit hd
    (.conseq .part (hr.wk_reg cl .unit) (fun _ _ hx => hx.1))

private theorem free_exact (cl : CLaw.SubstClosed (eff 𝔸) Ax)
    (inst : Ax L (.op SEOp.free l r.wk) (.exhale .unit (ptAny l).wk r.wk)
      ((liftA T (ptAny l)).star F))
    (hr : D Ax (.reg .part L r F ε)) :
    D Ax (.eqReg b L (.op SEOp.free l r.wk)
      (.exhale .unit (pt l v).wk r.wk) ((liftA T (pt l v)).star F)) := by
  have hf : D Ax (.reg .part L (.op SEOp.free l r.wk)
      ((liftA T (ptAny l)).star F) ((eff 𝔸).seq ((eff 𝔸).act SEOp.free l) ε)) := by
    apply CDer.op (Sg := specs 𝔸) (f := SEOp.free) .part l .unit (F := F)
    change D Ax (.reg .part L.wk r.wk ((liftA T .emp).star F.wk) _)
    rw [liftA_emp, emp_star]
    exact hr.wk_reg cl .unit
  have e : ((liftA T (pt l v)).star F).Entails ((liftA T (ptAny l)).star F) := by
    rintro γ w ⟨x, y, ⟨hx, ht, ho⟩, hy, hj⟩
    exact ⟨x, y, ⟨⟨_, hx⟩, ht, ho⟩, hy, hj⟩
  have ha := exhale_typed cl _ (det_any l) hr
  have hb := exhale_typed cl _ (det_cell l v) hr
  have eq := CDer.law' (b := b) (.ax inst) hf ha
  exact (eq.eqConseq e).transReg (.law' (.exhaleWeaken (P := (pt l v).wk) (P' := (ptAny l).wk)
    (F := F) .unit _ (fun _ _ hx => ⟨_, hx⟩) (det_any l)) (.conseq .part ha e) hb)

/-- Cancel an allocation and immediate free from one partial suffix typing.
Two instances of the signature suffice, with substitution closure for
weakening. The suffix may contain arbitrary thread operations. -/
theorem alloc_free_via_new (cl : CLaw.SubstClosed (eff 𝔸) Ax)
    (v : Tm sig .pure Γ ValT) (hr : D Ax (.reg .part L r F ε))
    (free : Ax L.wk (.op SEOp.free (.var .z) r.wk.wk)
      (.exhale .unit (ptAny (.var .z)).wk r.wk.wk)
      ((liftA T (ptAny (.var .z))).star (F.wk (A := LocT))))
    (alloc : let U : Assn (model 𝔸) (LocT :: Γ) := pt (.var .z) v.wk
      let a := CTm.exhale .unit U.wk r.wk.wk
      Ax L (.op SEOp.alloc v a) (.new (.inhale .unit U.wk a.wk)) F) :
    D Ax (.eqReg b L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) r F) := by
  let U : Assn (model 𝔸) (LocT :: Γ) := pt (.var .z) v.wk
  have post : ((specs 𝔸).sp SEOp.alloc).postAt v .unit = U := by
    ext γ w
    change w = Heap.single γ.2 ((model 𝔸).val v γ.1) ↔ w ∈ (pt (.var .z) v.wk).sat γ
    rw [mem_pt, Std.val_var_z, Model.val_wk']
  have hw := hr.wk_reg cl LocT
  have eq := free_exact (b := b) (v := v.wk) cl free hw
  have typed := exhale_typed cl U (det_cell (.var .z) v.wk) hw
  change D Ax (.eqReg _ _ _ _ ((liftA T U).star F.wk)) at eq
  have hc := typed
  rw [← post] at eq hc
  have e := CDer.congOp (Sg := specs 𝔸) (L := L) (F := F) (f := SEOp.alloc) v .unit eq
  have t := CDer.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (L := L) (F := F) (f := SEOp.alloc)
    (ε := Fx.detNb.both ε) .part v .unit hc
  have pre : ((specs 𝔸).sp SEOp.alloc).preAt v .unit = .emp := Assn.ext fun _ => rfl
  rw [pre, liftA_emp, emp_star] at e t
  rw [post] at t
  have ti := CDer.inhale (P := U.wk) (F := F.wk) (typed.wk_reg cl .unit)
  have tn := CDer.new (𝓔 := eff 𝔸) (P := F) (ε := Fx.none.both (Fx.detNb.both ε)) .part
    (.conseq .part ti (fun _ _ x => x.1))
  have bridge := CDer.law' (b := b) (.ax alloc) t tn
  have hd : ∀ γ, (((U.wk (A := .unit)).wk (A := .unit)).fam γ).Determinate :=
    fun γ => det_cell (.var .z) v.wk γ.1
  rw [weaken_exhale] at bridge tn
  exact e.transReg (bridge.transReg (.law' (.newInhaleExhale r (ResourceLaws.fresh_room v) hd) tn hr))

end SSA.LawsAudit.Recovery.Proofs
