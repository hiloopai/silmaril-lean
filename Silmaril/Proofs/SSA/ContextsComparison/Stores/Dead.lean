module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.ContextsComparison.UpTo.Thms

/-! # Derived heap equations in Neel Krishnaswami’s concurrent §4.11 -/

public section

namespace SSA.ContextsComparison.Stores.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "Der" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "LocT" => Ty.base SBase.loc
local notation "ValT" => Ty.base SBase.val

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ LocT} {w : Tm sig .pure Γ ValT} {b : Bool}

private theorem formula_id (p : FmlIn T Γ) : p.subst (Subst.id Γ) = p := by
  cases p
  simp [FmlIn.subst, FmlIn.map, Model.substEnv_id]

private theorem term_id {K : sig.CTy} (t : CTm T Γ k K) : t.subst (Subst.id Γ) = t := by
  induction t <;> simp_all [CTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id, formula_id]

private theorem subst_drop {A : sig.Ty} (r : CTm T Γ k .reg) (v : Tm sig .pure Γ A) :
    r.wk.subst₁ v = r := by
  rw [CTm.subst₁, CTm.wk_eq_subst, CTm.subst_subst, Subst.wk_comp_cons]
  exact term_id r

private theorem havoc_wk {A : sig.Ty} (r : CTm T Γ k .reg) :
    (CTm.havoc (ptAny l) r).wk (A := A) = CTm.havoc (ptAny l.wk) r.wk := by
  rw [CTm.wk_eq_subst, CTm.subst_havoc, ptAny_substS, Tm.subst_ofRen, ← CTm.wk_eq_subst]

private theorem write_post :
    ((liftA T ((spec SEOp.write).postAt (.pair l w) .unit)).star F.wk).Entails
      (((liftA T (ptAny l)).star F).wk) := by
  rw [write_postAt]
  rintro ⟨γ, x⟩ p ⟨a, u, ⟨ha, ht, ho⟩, hu, j⟩
  exact ⟨a, u, ⟨⟨_, ha⟩, ht, ho⟩, hu, j⟩

private theorem typed_store {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ}
    (h : Der (.reg .part L r ((liftA T (ptAny l)).star F) ε)) :
    Der (.reg .part L (.op SEOp.write (.pair l w) r.wk) ((liftA T (ptAny l)).star F)
      ((eff 𝔸).seq ((eff 𝔸).act SEOp.write (.pair l w)) ε)) := by
  have t := h.wk_reg (CLaw.substClosed ax_substClosed) .unit
  rw [← write_preAt l w .unit]
  have t' := CDer.conseq .part t (write_post (w := w))
  exact CDer.op (Sg := specs 𝔸) (L := L) (F := F) .part (f := SEOp.write) (.pair l w) .unit t'

private theorem determinate (l : Tm sig .pure Γ LocT) :
    ∀ γ, (((ptAny (𝔸 := 𝔸) l).wk (A := .unit)).fam γ).Determinate := by
  intro γ
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

/-- Eliminate a dead store when the continuation ignores the cell for
every content. No local, deterministic or total continuation is required. -/
theorem dead_store {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ} (w : Tm sig .pure Γ ValT)
    (h : Der (.reg .part L r ((liftA T (ptAny l)).star F) ε))
    (ig : Der (.eqReg b L r (CTm.havoc (ptAny l) r) ((liftA T (ptAny l)).star F))) :
    Der (.eqReg b L (.op SEOp.write (.pair l w) r.wk) r ((liftA T (ptAny l)).star F)) := by
  have cl : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) := CLaw.substClosed ax_substClosed
  have hd := determinate (𝔸 := 𝔸) l
  have t := UpTo.typing cl hd h
  have s := typed_store (w := w) t
  have e := CDer.congOp (Sg := specs 𝔸) (L := L) (F := F) (f := SEOp.write) (.pair l w) .unit
    ((ig.wk_eqReg cl .unit).eqConseq (write_post (w := w)))
  rw [write_preAt, havoc_wk] at e
  rw [havoc_wk] at s
  exact .transReg e (.transReg (CDer.law' (.ax (Std.ax.writeHavoc l w r)) s t) (.symmReg ig))

private theorem dead_known {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ}
    (h : Der (.reg .part L r ((liftA T (pt l w)).star F) ε)) :
    Der (.eqReg b L (.op SEOp.read l r.wk) r ((liftA T (pt l w)).star F)) := by
  have post : ((liftA T ((spec SEOp.read).postAt l w)).star F.wk).Entails
      (((liftA T (pt l w)).star F).wk) := by
    rintro _ _ ⟨a, u, ⟨ha, ht, ho⟩, hu, j⟩
    exact ⟨a, u, ⟨ha.2, ht, ho⟩, hu, j⟩
  have t := CDer.conseq .part (h.wk_reg (CLaw.substClosed ax_substClosed) ValT) post
  have o := CDer.op (Sg := specs 𝔸) (L := L) (F := F) (ε := ε) .part (f := SEOp.read) l w t
  rw [read_preAt] at o
  have a := Std.ax.read (𝔸 := 𝔸) (L := L) (P := (liftA T (pt l w)).star F) l w r.wk (by
    rintro _ _ ⟨a, u, ha, _, j⟩
    exact ⟨a, u, ha, trivial, j⟩)
  rw [subst_drop] at a
  exact .law' (.ax a) o h

/-- A read with unused result can be deleted even for unknown contents.
Open the existential value and use the heap law at that value. -/
theorem dead_read {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ}
    (h : Der (.reg .part L r ((liftA T (ptAny l)).star F) ε)) :
    Der (.eqReg b L (.op SEOp.read l r.wk) r ((liftA T (ptAny l)).star F)) := by
  let Q : CAssn T (ValT :: Γ) := (liftA T (pt l.wk (.var .z))).star F.wk
  have narrow : Q.Entails (((liftA T (ptAny l)).star F).wk) := by
    rintro ⟨γ, x⟩ _ ⟨a, u, ⟨ha, ht, ho⟩, hu, j⟩
    rw [mem_pt, Model.val_wk', Std.val_var_z] at ha
    exact ⟨a, u, ⟨⟨x, ha⟩, ht, ho⟩, hu, j⟩
  have cover : ((liftA T (ptAny l)).star F).Entails Q.ex := by
    rintro γ _ ⟨a, u, ⟨⟨x, ha⟩, ht, ho⟩, hu, j⟩
    refine ⟨x, a, u, ⟨?_, ht, ho⟩, hu, j⟩
    rw [mem_pt, Model.val_wk', Std.val_var_z]
    exact ha
  have t := CDer.conseq .part (h.wk_reg (CLaw.substClosed ax_substClosed) ValT) narrow
  have e := dead_known (b := b) t
  have wk : (CTm.op SEOp.read l r.wk).wk (A := ValT) = .op SEOp.read l.wk r.wk.wk := by
    change CTm.op SEOp.read l.wk (r.wk.ren Ren.wk.lift) = _
    rw [← CTm.subst_ofRen, ← Subst.lift_ofRen, CTm.subst_wk, ← CTm.wk_eq_subst]
  rw [← wk] at e
  exact .eqConseq (.eqEx e) cover

/-- Eliminate a write before an exit protected by havoc. Instantiating
the suffix with a jump gives the expanded form of the up-to law. -/
theorem dead_before_havoc {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ} (w : Tm sig .pure Γ ValT)
    (h : Der (.reg .part L r ((liftA T (ptAny l)).star F) ε)) :
    Der (.eqReg b L (.op SEOp.write (.pair l w) (CTm.havoc (ptAny l) r).wk)
      (CTm.havoc (ptAny l) r) ((liftA T (ptAny l)).star F)) := by
  have cl : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) := CLaw.substClosed ax_substClosed
  have hd := determinate (𝔸 := 𝔸) l
  exact dead_store w (UpTo.typing cl hd h) (.symmReg (UpTo.idem cl hd h))

end SSA.ContextsComparison.Stores.Proofs
