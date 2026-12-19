module

public import Silmaril.Proofs.SSA.WriteExcursion.Store
public import Silmaril.SSA.HavocDerivations.Allocation.Thms

/-! # Moving a changing write under the allocating binder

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

local notation "K" => Ty.base SBase.loc

private theorem alloc_post (v : Word Γ) :
    (sp SEOp.alloc).postAt v .unit = pt (.var .z) v.wk := by
  refine Assn.ext (fun γ => Set.ext (fun p => ?_))
  rw [mem_pt, Std.val_var_z, Model.val_wk']
  rfl

variable {z z' : CTm (thr A) (.base .loc :: Γ) k .reg}

private theorem alloc_type (h : D (.reg .part L.wk z (input Q.wk (pt (.var .z) u.wk) F.wk) ε)) :
    D (.reg .part L (.op SEOp.alloc u z) ((liftA T Q).star F) Fx.none) := by
  rw [← alloc_post, input_swap] at h
  have a := CDer.op (𝓔 := eff A) (L := L) (Sg := specs A) (F := (liftA T Q).star F)
    (ε := ε) (f := SEOp.alloc) .part u .unit h
  rw [alloc_preAt, liftA_emp, emp_star] at a
  exact .subEffectReg .part a (Fx.le_none _)

private theorem alloc_eq (h : D (.eqReg b L.wk z z' (input Q.wk (pt (.var .z) u.wk) F.wk))) :
    D (.eqReg b L (.op SEOp.alloc u z) (.op SEOp.alloc u z') ((liftA T Q).star F)) := by
  rw [← alloc_post, input_swap] at h
  have e := CDer.congOp (L := L) (Sg := specs A) (F := (liftA T Q).star F) (f := SEOp.alloc) u .unit h
  rwa [alloc_preAt, liftA_emp, emp_star] at e

private theorem new_store (u : Word Γ)
    (h : D (.reg .part L.wk z (input Q.wk (pt (.var .z) v.wk) F.wk) ε)) :
    D (.reg .part L.wk (put (.var .z) v.wk z) (input Q.wk (pt (.var .z) u.wk) F.wk) Fx.none) := by
  rw [input_swap, input, star_comm] at h ⊢
  exact (wide_type h).conseq .part drop_value

private theorem fold_write (u : Word Γ)
    (h : D (.reg .part L.wk z (input Q.wk (pt (.var .z) v.wk) F.wk) ε)) :
    D (.eqReg b L (.op SEOp.alloc u (put (.var .z) v.wk z)) (.op SEOp.alloc v z)
      ((liftA T Q).star F)) :=
  .law' (.ax (.allocWrite u v z)) (alloc_type (new_store u h)) (alloc_type h)

private theorem move (cell : Q.Entails (ptAny x)) (u : Word Γ)
    (h : D (.reg .part L.wk z (input Q.wk (pt (.var .z) v.wk) F.wk) ε)) :
    D (.eqReg b L (.op SEOp.alloc u (CTm.havoc Q.wk (put (.var .z) v.wk z)))
      (.op SEOp.alloc u (put (.var .z) v.wk (CTm.havoc Q.wk z))) ((liftA T Q).star F)) := by
  have inU := new_store u h
  rw [← alloc_post] at inU
  have inV := h
  rw [← alloc_post] at inV
  have hd := from_cell cell
  have hz := ContextsComparison.UpTo.typing closed (Q := Q.wk (A := K)) (fun γ => hd γ.1) h
  have a := (alloc_commute (b := b) cell inU).symmReg
  have e := ContextsComparison.UpTo.congruence closed hd (fold_write (b := b) u h)
  have c := alloc_commute (b := b) cell inV
  exact a.transReg (e.transReg (c.transReg (fold_write (b := b) (v := v) (F := F) u hz).symmReg))

/-- An enclosing allocation permits all three placements in the original
table. Both values are parameters before the allocation. The suffix can
use the allocated address and the actual write response. -/
theorem fresh (m : Placement) (cell : Q.Entails (ptAny x)) (u v : Word Γ)
    {r : CTm (thr A) (.unit :: .base .loc :: Γ) k .reg}
    (hr : D (.reg .part L.wk.wk r
      (input Q.wk (pt (.var .z) v.wk) F.wk).wk ε)) :
    D (.eqReg b L (.op SEOp.alloc u (m.region Q.wk .write (.pair (.var .z) v.wk) r))
      (.op SEOp.alloc u (Placement.after.region Q.wk .write (.pair (.var .z) v.wk) r))
      ((liftA T Q).star F)) := by
  have hd := from_cell cell
  have n (p : Placement) := alloc_eq (b := b) (L := L) (u := u) (Q := Q) (F := F)
    (normalized (Q := Q.wk (A := K)) (v := v.wk) (fun γ => hd γ.1) hr p u.wk)
  cases m with
  | before =>
    have eq := move (b := b) (v := v) (L := L) (F := F) cell u (sub_type hr)
    dsimp only [put] at eq
    rw [wk_havoc] at eq
    exact (n .before).transReg (eq.transReg (n .after).symmReg)
  | after => exact (n .after).transReg (n .after).symmReg
  | both =>
    have hw : (Q.wk (A := K)).Entails (ptAny x.wk) := by
      intro γ h inQ
      rw [mem_ptAny, Model.val_wk']
      exact cell γ.1 inQ
    have post : D (.reg .part L.wk.wk r
        (input Q.wk.wk ((sp SEOp.write).postAt (.pair (.var .z) v.wk) .unit) F.wk.wk) ε) := by
      rw [write_postAt]
      exact hr
    have e := cell_past (b := b) (F := F.wk) (f := .write) (e := .unit)
      (v := .pair (.var .z) v.wk) hw post
    exact alloc_eq (L := L) (u := u) (e.eqConseq (narrow u.wk))

/-- When y is obtained by allocating u, the restoring excursion itself
can be erased, even when the continuation publishes y or uses its contents. -/
theorem fresh_visit (x : Key Γ) (u v : Word Γ)
    {s : CTm (thr A) (.base .loc :: Γ) k .reg}
    (h : D (.reg .part L.wk s (known x.wk (.var .z) u.wk) ε)) :
    D (.eqReg b L (.op SEOp.alloc u (visit x.wk (.var .z) u.wk v.wk s))
      (.op SEOp.alloc u (reset x.wk s)) (liftA T (ptAny x))) := by
  have wx : (ptAny (𝔸 := A) x).wk (A := K) = ptAny x.wk := by
    rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, ptAny_substS, Tm.subst_ofRen]
  have pre (w : Word Γ) :
      input (ptAny (𝔸 := A) x).wk (pt (.var .z) w.wk) ((Assn.emp : CAssn T Γ).wk (A := K)) =
        known x.wk (.var .z) w.wk := by
    rw [wx, input, show (Assn.emp : CAssn T Γ).wk (A := K) = .emp from rfl, star_emp]
  have back := put_type (v.wk : Word (K :: Γ)) h
  rw [← pre v] at back
  have f := move (b := b) (L := L) (Q := ptAny x) (F := .emp) (v := v) (entails_refl _) u back
  rw [wx, star_emp] at f
  have overwriteKnown := reset_eq ((overwrite (b := b) u.wk v.wk h).transReg (same h))
  change D (.eqReg b L.wk _ _ (known x.wk (.var .z) u.wk)) at overwriteKnown
  rw [← pre u] at overwriteKnown
  have g := alloc_eq (L := L) (Q := ptAny x) (F := .emp) (u := u) overwriteKnown
  rw [star_emp] at g
  exact f.symmReg.transReg g

end SSA.WriteExcursion.Proofs
