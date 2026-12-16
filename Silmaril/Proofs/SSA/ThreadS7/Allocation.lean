module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.ThreadS7.Availability
import Silmaril.Proofs.SSA.ThreadS7.Actions
import Silmaril.SSA.ResourceLaws.Write.Thms
import Silmaril.SSA.ResetSimulation.Cell.Thms

/-! # Allocation and cell refill in the two typing modes

New S7 proofs about Neel Krishnaswami's standard heap.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}

/-- A transfer to a specified cell is never globally available in a live context.
Even the fresh binder does not relax the pinned inhaleTotal rule. -/
theorem no_total_alloc_new (v : Tm sig .pure Γ (.base .val))
    (s : CTm (thr 𝔸) (.unit :: .base .loc :: Γ) l .reg) (live : ∃ γ, (P.sat γ).Nonempty) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (.new (.inhale .unit (pt (.var .z) v.wk).wk s)) P ε) := by
  intro d
  have a := fresh_inhale_requires d live
  obtain ⟨γ, _⟩ := live
  obtain ⟨x⟩ := (inferInstance : Nonempty 𝔸)
  apply ResetSimulation.Cell.not_available (N := 𝔸) (Γ := .base .loc :: Γ) (.var .z) (γ, x)
  intro δ f
  obtain ⟨b, p, h, hj⟩ := a δ f
  exact ⟨b, p, ⟨_, h⟩, hj⟩

/-- No leading unspecified-cell havoc on a live input admits a total
typing. This applies in particular to havoc-free. -/
theorem no_total_cell_havoc (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) Γ l .reg)
    (live : ∃ γ, (P.sat γ).Nonempty) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (CTm.havoc (ptAny a) r) P ε) :=
  fun d => ResetSimulation.Cell.not_available a live.choose ((havoc_requires d).2 rfl live)

/-- The framed allocation rule starts with this cell at the result location. -/
theorem alloc_post (v : Tm sig .pure Γ (.base .val)) (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.alloc).postAt v e = pt (.var .z) v.wk := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext h
  change h = Heap.single x ((model 𝔸).val v γ) ↔ _
  erw [mem_pt, SSA.Std.val_var_z, Ref.Model.val_wk']

private def side (b : Bool) (v : Tm sig .pure Γ (.base .val))
    (r : CTm (thr 𝔸) (.base .loc :: Γ) l .reg) : CTm (thr 𝔸) Γ l .reg :=
  if b then .new (.inhale .unit (pt (.var .z) v.wk).wk r.wk) else .op SEOp.alloc v r

private theorem wkSide {B : sig.Ty} (b : Bool) (v : Tm sig .pure Γ (.base .val))
    (r : CTm (thr 𝔸) (.base .loc :: Γ) l .reg) :
    (side b v r).wk (A := B) = side b (v.subst (.ofRen Ren.wk)) (r.subst (Subst.ofRen Ren.wk).lift) := by
  rw [CTm.wk_eq_subst]
  cases b <;> simp only [side, Bool.false_eq_true, ↓reduceIte, CTm.subst, CTm.subst_wk,
    Assn.substS_wk, pt_substS, Tm.subst_wk, Tm.subst_lift_z]

private theorem atGenerator {δ : (eff 𝔸).E Γ} {c : CRule} (b : Bool) (v : Tm sig .pure Γ (.base .val))
    (r : CTm (thr 𝔸) (.base .loc :: Γ) l .reg) (hc : c.isStr = false)
    (d : CStep (specs 𝔸) (eff 𝔸) (ax 𝔸) (CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv)
      c (.reg μ L (side b v r) P δ)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (side (!b) v r) P Fx.none) := by
  cases b with
  | false =>
    obtain ⟨e, F, a, rfl, _, k⟩ := d.op_inv hc
    erw [alloc_preAt v e, liftA_emp, emp_star]
    erw [alloc_post v e] at k
    have body : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
        (.reg .part L.wk r (((liftA (thr 𝔸) (pt (.var .z) v.wk)).star F.wk).and Assn.fresh) a) := by
      rcases k with h | ⟨_, h⟩
      · exact .conseq _ (h.toCDer.toMode_reg (.part μ)) (fun _ _ e => e.1)
      · exact h.toCDer.toMode_reg (.part μ)
    have under := body.wk_reg (CLaw.substClosed ax_substClosed) .unit
    refine .subEffectReg _ (.new .part (ε := Fx.none.both a)
      (.inhale (𝓔 := eff 𝔸) (ε := (eff 𝔸).wk a) (.conseq _ under ?_))) (Fx.le_none _)
    rintro γ w ⟨p, f, hp, ⟨hf, fresh⟩, hj⟩
    exact ⟨⟨p, f, hp, hf, hj⟩, fresh⟩
  | true =>
    obtain ⟨a, _, g⟩ := d.new_inv hc
    have h := g.inhale_inv' CRule.noRoInv_of_isGen CRule.not_noRoInv (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)
    have k := CDer.exReg μ h.toCDer
    have body : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L.wk r
        (((liftA (thr 𝔸) (((specs 𝔸).sp SEOp.alloc).postAt v .unit)).star P.wk).and Assn.fresh) a) := by
      erw [alloc_post v .unit]
      refine .conseq _ (k.toMode_reg (.part μ)) ?_
      rintro γ w ⟨⟨p, f, hp, hf, hj⟩, fresh⟩
      exact ⟨PUnit.unit, p, f, hp, ⟨hf, fresh⟩, hj⟩
    have op := CDer.opFresh (Sg := specs 𝔸) (𝓔 := eff 𝔸) (f := SEOp.alloc)
      (L := L) (F := P) (ε := a) .part v .unit rfl body
    erw [alloc_preAt v .unit, liftA_emp, emp_star] at op
    exact .subEffectReg _ op (Fx.le_none _)

private theorem exchange {s : CTm (thr 𝔸) Γ l .reg} {δ : (eff 𝔸).E Γ}
    (d : GenReg (specs 𝔸) (ax 𝔸) CRule.NoRoInv
      (CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv) μ L s P δ) :
    ∀ b v r, s = side b v r → CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (side (!b) v r) P Fx.none) := by
  induction d with
  | rule _ _ hc d _ hl hp _ =>
    rintro b v r rfl
    exact .conseq _ (.narrowReg _ (atGenerator b v r hc d) hl) hp
  | or _ _ hp a g =>
    exact fun b v r e => .conseq _ (.or _ (a b v r e) (g b v r e)) hp
  | ex _ hp ih =>
    rintro b v r rfl
    have g := ih b _ _ (wkSide b v r)
    rw [← wkSide] at g
    exact .conseq _ (.exReg (𝓔 := eff 𝔸) (ε := Fx.none) _ g) hp
  | bot hp => exact fun _ _ _ _ => .subEffectReg _ (.conseq _ (.bot _) hp) (Fx.le_none _)

/-- Expand a heap allocation at the same grade in partial mode. -/
theorem alloc_new {v : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.alloc v r) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) P ε) := by
  have h := exchange (d.gen_reg CRule.noRoInv_of_isGen CRule.not_noRoInv
    (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)) false v r rfl
  have g := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg _ h (.symmReg (.law (.ax (.allocNew v r)) (fun _ x => x) g h)) g

/-- Recover a heap allocation from its ghost presentation, preserving mode and grade. -/
theorem new_alloc {v : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.alloc v r) P ε) := by
  cases μ with
  | part =>
    have h := exchange (d.gen_reg CRule.noRoInv_of_isGen CRule.not_noRoInv
      (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)) true v r rfl
    exact .eqEffectReg _ h (.law (.ax (.allocNew v r)) (fun _ x => x) h d.toCDer) d.toCDer
  | tot =>
    exact .subEffectReg _ (.conseq _ (.bot _)
      (fun γ w hw => (no_total_alloc_new v _ ⟨γ, w, hw⟩ d.toCDer).elim)) (Fx.one_le _)

/-- Introducing an unused allocation and immediately freeing its cell
preserves the grade by the inner heap law, even in total mode. -/
theorem alloc_free_expand (v : Tm sig .pure Γ (.base .val)) {r : CTm (thr 𝔸) Γ l .reg}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) P ε) := by
  have k := (d.wk_reg (CLaw.substClosed ax_substClosed) (.base .loc)).wk_reg (CLaw.substClosed ax_substClosed) .unit
  have fr : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L.wk (.op SEOp.free (.var .z) r.wk.wk)
      ((liftA (thr 𝔸) (((specs 𝔸).sp SEOp.alloc).postAt v .unit)).star P.wk) (Fx.detNb.both ε)) := by
    erw [alloc_post v .unit]
    refine .conseq μ (CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (f := SEOp.free) (F := P.wk) (ε := ε)
      μ (.var .z) .unit ?_) ?_
    · erw [free_postAt, liftA_emp, emp_star]
      exact k
    · rintro γ w ⟨p, f, ⟨h, hp⟩, hf, hj⟩
      exact ⟨p, f, ⟨⟨_, h⟩, hp⟩, hf, hj⟩
  have op := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (f := SEOp.alloc) (F := P) (ε := Fx.detNb.both ε) μ v .unit fr
  erw [alloc_preAt v .unit, liftA_emp, emp_star] at op
  have src := d.toMode_reg (.part μ)
  exact .eqEffectReg _ op (.law (.ax (.allocFree v r)) (fun _ x => x) (op.toMode_reg (.part μ)) src) src

private theorem genRound {s : CTm (thr 𝔸) Γ l .reg} {δ : (eff 𝔸).E Γ}
    (d : GenReg (specs 𝔸) (ax 𝔸) CRule.NoRoInv
      (CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv) μ L s P δ) :
    ∀ v (r : CTm (thr 𝔸) Γ l .reg), s = .op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk) →
      CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r P δ) := by
  have adm := CRule.noRoInv_of_isGen
  induction d with
  | @rule Γ l μ μ₀ L L₀ s P P₀ δ δ₀ c _ hc d hm hl hp he =>
    rintro v r rfl
    obtain ⟨e, F, a, rfl, rfl, k⟩ := d.op_inv hc
    erw [alloc_preAt v e, liftA_emp, emp_star] at hp
    erw [alloc_post v e] at k
    let X := ((liftA (thr 𝔸) (pt (.var .z) v.wk)).star F.wk).and Assn.fresh
    have fr : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
        (.reg μ₀ L₀.wk (.op SEOp.free (.var .z) r.wk.wk) X ((eff 𝔸).wk a)) := by
      rcases k with h | ⟨_, h⟩
      · exact .conseq (adm _ rfl) _ h (fun _ _ e => e.1)
      · exact h
    have g := (free_exhale_on _ _).mp fr
    have h := g.gen_reg adm CRule.not_noRoInv (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)
    have body := h.exhale_frame_aux (fun h _ => h) adm _ r.wk X rfl (.refl _)
    have residual := CDerOn.exReg (adm _ rfl) μ₀ body
    refine .subEffectReg (adm _ rfl) _ (.narrowReg (adm _ rfl) _
      (.conseq (adm _ rfl) _ (residual.toMode_reg (adm _ rfl) hm) ?_) hl)
      ((Fx.both_le_right ..).trans he)
    intro γ w hw
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ ∪ supp (𝔸 := 𝔸) w.1.1)
    rw [Finset.mem_union, not_or] at hx
    obtain ⟨_, p, hcell, y, hj⟩ := ResourceLaws.fresh_room v γ w.1.1 x hx.1 hx.2
    let q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml := ((p, emp), .none)
    let z : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml := ((y, w.1.2), w.2)
    have j : Join q w z := ⟨⟨join_comm hj, join_comm (join_emp _)⟩, join_comm (join_emp _)⟩
    have fresh := Finset.disjoint_of_subset_left (supp_ofName_subset (I := model 𝔸) x)
      (Finset.disjoint_singleton_left.mpr hx.1)
    exact ⟨(model 𝔸).ofName x, PUnit.unit, q, z, ⟨⟨_, hcell⟩, rfl, rfl⟩,
      ⟨⟨q, w, ⟨hcell, rfl, rfl⟩, hp γ hw, j⟩, fresh⟩, j⟩
  | or _ _ hp a g =>
    exact fun v r e => .conseq (adm _ rfl) _ (.or (adm _ rfl) _ (a v r e) (g v r e)) hp
  | ex _ hp ih =>
    rintro v r rfl
    refine .conseq (adm _ rfl) _ (.exReg (adm _ rfl) _ (ih (v.subst (.ofRen Ren.wk)) r.wk ?_)) hp
    rw [CTm.wk_eq_subst]
    simp only [CTm.subst, CTm.subst_wk, Tm.subst_lift_z, ← CTm.wk_eq_subst]
  | bot hp => exact fun _ _ _ =>
      .subEffectReg (adm _ rfl) _ (.conseq (adm _ rfl) _ (.bot (adm _ rfl) _) hp) (Fx.one_le _)

/-- Contract allocation followed by free, keeping both mode and the inversion rules.
A name fresh for the input heap witnesses the residual frame. -/
theorem alloc_free_contract {v : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) Γ l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r P ε) :=
  genRound (d.gen_reg CRule.noRoInv_of_isGen CRule.not_noRoInv (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)) v r rfl

end SSA.ThreadS7.Arguments
