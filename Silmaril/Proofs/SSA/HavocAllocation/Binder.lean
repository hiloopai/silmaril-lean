module

public import Silmaril.SSA.HavocAllocation.Defs
public import Silmaril.SSA.HavocDerivations.Allocation.Thms
public import Silmaril.SSA.HavocDerivations.Empty.Thms

/-! # Moving only the name binder through a precise reset -/

public section

namespace SSA.HavocAllocation.Proofs

open Ref SSA.Std HavocDerivations ContextsComparison
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {k : sig.LTy}

local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
local notation "Loc" => Ty.base SBase.loc
local notation "post" => Spec.postAt (Specs.sp (specs A) SEOp.alloc)

variable {Q : Assn (model A) Γ} {F : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k}
  {s : CTm (thr A) Γ k .reg} {w : Tm sig .pure Γ (.base .val)}
  {r : CTm (thr A) (.base .loc :: Γ) k .reg} {ε : Fx} {b : Bool}

private theorem closed : CLaw.SubstClosed (eff A) (ax A) :=
  CLaw.substClosed ax_substClosed

private theorem supply_type (h : D (.reg .part L s ((liftA T Q).star F) ε)) :
    D (.reg .part L (supply Q s) F Fx.none) :=
  .subEffectReg .part (CDer.inhale (𝓔 := eff A) (ε := ε) (h.wk_reg closed .unit)) (Fx.le_none _)

private theorem new_type (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (.new r) F Fx.none) :=
  .subEffectReg .part (.new (ε := ε) .part (.conseq .part h fun _ _ x => x.1)) (Fx.le_none _)

private theorem under_unit {B : sig.Ty} (Q : Assn (model A) Γ) :
    (Q.wk (A := .unit)).ren (Ren.wk (A := B)).lift = (Q.wk (A := B)).wk := by
  rw [← Assn.substS_ofRen, ← Subst.lift_ofRen, Assn.substS_wk, Assn.substS_ofRen, ← Assn.wk_eq_ren]

private theorem swap_unit (r : CTm T (Loc :: Γ) k .reg) :
    (r.wk (A := .unit)).ren Ren.swap = r.ren Ren.wk.lift := by
  rw [CTm.wk, CTm.ren_ren]
  congr 1
  funext B x
  cases x <;> rfl

private theorem split_reset (Q : Assn (model A) Γ) (s : CTm T Γ k .reg) :
    CTm.havoc Q s = .exhale .unit Q.wk (supply Q s).wk := by
  change CTm.havoc Q s = .exhale .unit Q.wk
    (.inhale .unit (Q.wk.ren Ren.wk.lift) (s.wk.ren Ren.wk.lift))
  rw [under_unit, ← CTm.subst_ofRen, ← Subst.lift_ofRen, CTm.subst_wk, ← CTm.wk_eq_subst]
  rfl

theorem havoc_new (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r ((liftA T Q.wk).star F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.new r)) (.new (CTm.havoc Q.wk r)) ((liftA T Q).star F)) := by
  have nr := new_type (L := L) (F := (liftA T Q).star F) h
  have ni := new_type (L := L) (F := F) (supply_type h)
  have comm := CLaw.newCommInhale (𝓔 := eff A) (Ax := ax A) (Ty := D) (b := b) (L := L)
    (R := F) (P := Q.wk) (r.wk (A := .unit))
  rw [under_unit, swap_unit] at comm
  have ieq : D (.eqReg b L (.new (supply Q.wk r)) (supply Q (.new r)) F) :=
    .law' comm ni (supply_type nr)
  have xe := CDer.congExhale (L := L) (F := F) (P := Q.wk) .unit hd
    ((ieq.wk_eqReg closed .unit).eqConseq fun _ _ x => x.1)
  have xlaw := CLaw.newCommExhale (𝓔 := eff A) (Ax := ax A) (Ty := D) (b := b) (L := L)
    (R := (liftA T Q).star F) ((supply Q.wk r).wk (A := .unit)) hd
  rw [under_unit, swap_unit, ← split_reset] at xlaw
  have nx := new_type (L := L) (F := (liftA T Q).star F) (UpTo.typing closed (Q := Q.wk (A := Loc)) (fun γ => hd γ.1) h)
  have xn := CDer.exhale (𝓔 := eff A) (L := L) (F := F) (P := Q.wk) (ε := Fx.none) .part .unit hd
    ((ni.wk_reg closed .unit).conseq .part fun _ _ x => x.1)
  rw [split_reset]
  exact xe.symmReg.transReg (CDer.law' xlaw nx xn).symmReg

private theorem alloc_post : post w .unit = pt (.var .z) w.wk :=
  Assn.ext fun γ => Set.ext fun u => by
    show u = Heap.single γ.2 ((model A).val w γ.1) ↔ _
    rw [mem_pt, Std.val_var_z, Model.val_wk']

variable (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
  (h : CDer (specs A) (eff A) (ax A)
    (.reg .part L.wk r (input Q.wk (((specs A).sp SEOp.alloc).postAt w .unit) F.wk) ε))

include h in
private theorem cell_type :
    D (.reg .part L.wk (supply (pt (.var .z) w.wk) r) ((liftA T Q.wk).star F.wk) Fx.none) := by
  rw [alloc_post, input_swap] at h
  exact supply_type h

include h in
private theorem alloc_new :
    D (.eqReg b L (.op SEOp.alloc w r) (.new (supply (pt (.var .z) w.wk) r)) ((liftA T Q).star F)) := by
  have n := new_type (F := (liftA T Q).star F) (L := L) (cell_type h)
  rw [input_swap] at h
  have o := CDer.op (𝓔 := eff A) (Sg := specs A) (L := L) (F := (liftA T Q).star F) (ε := ε)
    .part (f := SEOp.alloc) w .unit h
  rw [alloc_preAt, liftA_emp, emp_star] at o
  exact .law' (.ax (.allocNew w r)) o n

include hd h

private theorem before :
    D (.eqReg b L (CTm.havoc Q (.op SEOp.alloc w r))
      (.new (body .before Q w r)) ((liftA T Q).star F)) :=
  (UpTo.congruence closed hd (alloc_new h)).transReg (havoc_new hd (cell_type h))

theorem expand (p : Placement) :
    D (.eqReg b L (p.region Q SEOp.alloc w r) (.new (body p Q w r)) ((liftA T Q).star F)) := by
  have hh := UpTo.typing closed (Q := Q.wk (A := Loc)) (fun γ => hd γ.1) h
  cases p with
  | before => exact before hd h
  | after => exact alloc_new (Q := Q) (F := F) (L := L) (w := w) hh
  | both => exact before (F := F) (L := L) (w := w) hd hh

theorem body_typed (p : Placement) :
    D (.reg .part L.wk (body p Q w r) ((liftA T Q.wk).star F.wk) Fx.none) := by
  have dw : ∀ γ, (((Q.wk (A := Loc)).wk (A := .unit)).fam γ).Determinate := fun γ => hd γ.1
  have a := cell_type (L := L) (F := F) (w := w) (Q := Q) (UpTo.typing closed dw h)
  cases p with
  | before => exact .subEffectReg .part (UpTo.typing closed dw (cell_type h)) (Fx.le_none _)
  | after => exact a
  | both => exact .subEffectReg .part (UpTo.typing closed dw a) (Fx.le_none _)

theorem placements_iff (p : Placement) :
    D (.eqReg b L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
      ((liftA T Q).star F)) ↔
    D (.eqReg b L (.new (body p Q w r)) (.new (body .after Q w r)) ((liftA T Q).star F)) := by
  have l := expand (b := b) hd h p
  have a := expand (b := b) hd h .after
  exact ⟨fun e => l.symmReg.transReg (e.transReg a), fun e => l.transReg (e.transReg a.symmReg)⟩

theorem empty_body (p : Placement) (empty : Q.Entails .emp) :
    D (.eqReg b L.wk (body p Q w r) (body .after Q w r) ((liftA T Q.wk).star F.wk)) := by
  have sub : (Q.wk (A := Loc)).Entails .emp := fun γ => empty γ.1
  cases p with
  | after => exact .reflReg (body_typed hd h .after)
  | both => exact erase_empty sub (body_typed hd h .after)
  | before =>
    have l := erase_empty (b := b) sub (cell_type h)
    have er := erase_empty (b := b) sub h
    change D (.eqReg b L.wk _ _ (input Q.wk (post w .unit) F.wk)) at er
    rw [alloc_post, input_swap] at er
    exact l.transReg (.congInhale (er.symmReg.wk_eqReg closed .unit))

omit h hd in
theorem response_typed :
    D (.reg .part (resultType Q SEOp.alloc w .unit).wk (response Loc)
      (input Q.wk (post w .unit) (.emp : CAssn T Γ).wk) Fx.none) := by
  rw [input_eq, wk_emp, star_emp]
  refine .conseq .part (.app .part (.stoup .part) (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, x⟩ t ht
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using ht

omit h in
theorem response_test_iff (p : Placement) :
    D (.eqReg b (resultType Q SEOp.alloc w .unit) (.new (body p Q w (response Loc)))
      (.new (body .after Q w (response Loc))) (liftA T Q)) ↔
    ∀ (F : CAssn T Γ) (k : sig.LTy) (L : LTyR (thr A).parts Γ k)
      (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε) →
      D (.eqReg b L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
        ((liftA T Q).star F)) := by
  have eq := placements_iff (b := b) (F := .emp) hd (response_typed (Q := Q) (w := w)) p
  rw [star_emp] at eq
  have test := response_iff (b := b) (p := p) (t := .after) (f := SEOp.alloc) (v := w)
    (e := .unit) hd (entails_refl _)
  rw [alloc_preAt, star_emp] at test
  simp only [input, liftA_emp, emp_star] at test
  exact eq.symm.trans test

omit h in
theorem removal_test_iff :
    D (.eqReg b (resultType Q SEOp.alloc w .unit)
      (.exhale .unit Q.wk (CTm.op SEOp.alloc w (supply Q.wk (response Loc))).wk)
      (.op SEOp.alloc w (.exhale .unit Q.wk.wk (supply Q.wk (response Loc)).wk))
      (liftA T Q)) ↔
    ∀ (p : Placement) (F : CAssn T Γ) (k : sig.LTy) (L : LTyR (thr A).parts Γ k)
      (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε) →
      D (.eqReg b L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
        ((liftA T Q).star F)) := by
  have ret := response_typed (Q := Q) (w := w)
  rw [alloc_post] at ret
  have m := (inhale_alloc (b := b) (L := resultType Q SEOp.alloc w .unit)
    (Q := Q) (w := w) (F := .emp) ret).wk_eqReg closed .unit
  have move := CDer.congExhale (L := resultType Q SEOp.alloc w .unit) (F := .emp)
    (P := Q.wk) .unit hd (m.eqConseq fun _ _ hx => hx.1)
  change D (.eqReg b _ (.exhale .unit Q.wk (supply Q (.op SEOp.alloc w (response Loc))).wk)
    (.exhale .unit Q.wk (CTm.op SEOp.alloc w (supply Q.wk (response Loc))).wk)
    ((liftA T Q).star .emp)) at move
  rw [star_emp, ← split_reset] at move
  rw [← split_reset]
  have test := response_iff (b := b) (p := .before) (t := .after) (f := SEOp.alloc) (v := w)
    (e := .unit) hd (entails_refl _)
  rw [alloc_preAt, star_emp] at test
  simp only [input, liftA_emp, emp_star] at test
  constructor
  · intro e p F k L r ε hr
    have eq := test.mp (move.transReg e) F k L r ε hr
    cases p with
    | before => exact eq
    | after => exact eq.symmReg.transReg eq
    | both =>
      rw [input_swap] at hr
      have t := CDer.op (𝓔 := eff A) (L := L) (F := (liftA T Q).star F)
        (ε := ε) .part (f := SEOp.alloc) w .unit hr
      rw [alloc_preAt, liftA_emp, emp_star] at t
      exact past_of_exchange hd t eq
  · intro equations
    exact move.symmReg.transReg (test.mpr (equations .before))

end SSA.HavocAllocation.Proofs
