module

public import Silmaril.SSA.RefillCalculus.Heap.Defs

/-! Typing and validity of three primitive expansions. Consequences
of Neel Krishnaswami's heap contracts in the smaller refill theory. -/

public section

namespace SSA.RefillCalculus.Proofs

open Nom SepAlg Ref SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model N)} {L : LTyR (model N) Γ k} {r s : RTm (model N) Γ k .reg}
  {P F : Assn (model N) Γ}

private theorem included (h : Expansion r s) : RuleCorrespondence.HeapRule F r s := by
  cases h with
  | write a v r =>
    rw [take, put_wk]
    exact .writeRefill a v r
  | alloc v r => exact .allocNew v r
  | release a r => exact .freeExhale a r.wk

/-- Sound for every judgment, in both modes. -/
theorem heap_sound {j : Judg (model N) E} (h : Der (heap N) E j) : j.Valid := by
  refine sound (Sg := primitives N) equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid ?_ h
  rintro _ _ _ _ _ _ ⟨e, hr, hs⟩
  exact RuleCorrespondence.heap_valid (included e) hr hs

private theorem expand (e : Expansion r s) (hr : TypReg L r F) (hs : TypReg L s F) :
    Der (heap N) E (.eqReg L r s F) := by
  have a : (heap N).ax L r s F := .inl ⟨e, hr, hs⟩
  have d := Der.ax (𝓔 := E) (Subst.id Γ) Assn.emp a
  simpa only [RuleCorrespondence.subst_identity, Assn.substS_id, LTyR.substS_id,
    LTyR.star_emp, SSA.Std.star_emp] using d

private theorem typed_wk (h : TypReg L r F) :
    ValidReg .part (L.wk (A := .unit)) r.wk F.wk Fx.none := by
  apply validReg_none_iff.mpr
  rintro ⟨γ, x⟩
  rw [RTm.den_wk, LTyR.post_wk]
  exact h γ

theorem put_type (h : TypReg L r (P.star F)) : TypReg L (put P r) F := by
  exact (ValidReg.inhale equivariant noInvent Heap.w1 (P := P.wk) (F := F) (typed_wk h)).typ

theorem take_type (prec : Silmaril.SSA.FixIgnores.Precise P) (h : TypReg L r F) :
    TypReg L (take P r) (P.star F) := by
  exact (ValidReg.exhale equivariant noInvent Heap.w1 (F := F) .unit prec
    ((typed_wk h).conseq (fun _ _ t => t.1))).typ

private theorem primitive {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
    (u : Tm sig .pure Γ ((specs N).sp f).G) {t : RTm (model N) (sig.etrg f :: Γ) k .reg}
    (h : TypReg L.wk t ((((specs N).sp f).postAt v u).star F.wk)) :
    TypReg L (.op f v t) ((((specs N).sp f).preAt v u).star F) := by
  exact (ValidReg.op equivariant noInvent Heap.w1 _ (specs_valid f)
    False.elim False.elim v u (validReg_none_iff.mpr h)).typ

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))

/-- Expand an inner store under a discarded unit result. -/
theorem store_wk (r : RTm (model N) Γ k .reg) :
    (store a v r).wk (A := .unit) = store a.wk v.wk r.wk := by
  unfold store
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst, Tm.subst_ofRen]
  rfl

theorem free_wk (r : RTm (model N) Γ k .reg) :
    (free a r).wk (A := .unit) = free a.wk r.wk := by
  unfold free
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst, Tm.subst_ofRen]

theorem cell_reset_wk (r : RTm (model N) Γ k .reg) :
    (RTm.havoc (ptAny a) r).wk (A := .unit) = RTm.havoc (ptAny a.wk) r.wk := by
  have e : (ptAny (𝔸 := N) a).wk (A := .unit) = ptAny a.wk := by
    ext δ w
    change (∃ v, w = Heap.single ((model N).val a δ.1) v) ↔
      ∃ v, w = Heap.single ((model N).val a.wk δ) v
    rw [Model.val_wk']
  rw [havoc_eq, take_wk, put_wk, e, ← havoc_eq]

/-- Expand a write from the partial contract of its continuation. -/
theorem write_expansion (h : TypReg L r ((pt a v).star F)) :
    Der (heap N) E (.eqReg L (store a v r) (take (ptAny a) (put (pt a v) r)) ((ptAny a).star F)) := by
  refine expand (.write a v r) ?_ (take_type (ResetSimulation.Cell.cell_precise a) (put_type h))
  rw [← write_preAt a v .unit]
  apply primitive (f := SEOp.write) (.pair a v) .unit
  rw [write_postAt]
  exact (typed_wk h).typ

theorem free_expansion (h : TypReg L r F) :
    Der (heap N) E (.eqReg L (free a r) (take (ptAny a) r) ((ptAny a).star F)) := by
  refine expand (.release a r) ?_ (take_type (ResetSimulation.Cell.cell_precise a) h)
  apply primitive (f := SEOp.free) a .unit
  change TypReg L.wk r.wk (Assn.emp.star F.wk)
  rw [SSA.Std.emp_star]
  exact (typed_wk h).typ

theorem alloc_post : ((specs N).sp SEOp.alloc).postAt v .unit = pt (.var .z) v.wk := by
  ext γ w
  change w = Heap.single γ.2 ((model N).val v γ.1) ↔ w ∈ (pt (.var .z) v.wk).sat γ
  rw [mem_pt, SSA.Std.val_var_z, Model.val_wk']

theorem alloc_expansion {t : RTm (model N) (.base .loc :: Γ) k .reg}
    (h : TypReg L.wk t ((pt (.var .z) v.wk).star F.wk)) :
    Der (heap N) E (.eqReg L (.op SEOp.alloc v t) (.new (put (pt (.var .z) v.wk) t)) F) := by
  refine expand (.alloc v t) ?_ ?_
  · have d := primitive (f := SEOp.alloc) v .unit ((alloc_post (N := N) v).symm ▸ h)
    change TypReg L _ (Assn.emp.star F) at d
    rwa [SSA.Std.emp_star] at d
  · exact (ValidReg.new equivariant noInvent Heap.w1 (P := F)
      ((validReg_none_iff.mpr (put_type h)).conseq (fun _ _ x => x.1))).typ

end SSA.RefillCalculus.Proofs
