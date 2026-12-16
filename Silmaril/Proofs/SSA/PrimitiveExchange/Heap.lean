module

public import Silmaril.SSA.PrimitiveExchange.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Model

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg

variable {Γ : Ctx sig} {z : sig.LTy} {L : LTyR model Γ z} {P Q : Assn model Γ} {k : Op}

theorem readOnly : model.ReadOnly Op.read := fun _ _ _ h => ⟨PUnit.unit, (Option.some.inj h).symm⟩

theorem heap_det (hk : k = .read ∨ k = .write ∨ k = .free ∨ k = .alloc) : model.Deterministic k := by
  rintro a w O h x hx y hy
  have hh := Option.some.inj h
  subst O
  rcases hk with rfl | rfl | rfl | rfl
  · exact hx.trans hy.symm
  · exact hx.trans hy.symm
  · exact hx.trans hy.symm
  · have he := newSet_eq (w := w) (l := 0) (by simp [supp_state])
    change x ∈ newSet w at hx
    change y ∈ newSet w at hy
    rw [he] at hx hy
    exact hx.trans hy.symm

private theorem equiv : model.M.Equivariant := Machine.withGhost_equivariant equivariant
private theorem invent : model.M.NoInvent := Machine.withGhost_noInvent noInvent w1

theorem read_eq (v : Tm sig .pure Γ (.base .loc)) (u : Tm sig .pure Γ (.base .val))
    (r : RTm model (.base .val :: Γ) z .reg) :
    AgreeReg (.op Op.read v r) (r.subst₁ u) P := by
  intro γ _ _ _ w _
  rw [RTm.den_subst₁]
  exact Machine.out_op_bind_uniq equiv invent (a := inst .read (model.val v γ))
    (x := model.val u γ) (funSupports_cont r γ id (fun _ _ => rfl)) rfl

theorem unit_step (hk : k = .write ∨ k = .free) (v : Tm sig .pure Γ (sig.esrc k))
    (r : RTm model Γ z .reg) : AgreeReg (.op k v r.wk) r P := by
  intro γ _ _ _ w _
  simp only [RTm.den, r.den_wk (A := sig.etrg k) γ]
  rcases hk with rfl | rfl
  · exact Machine.out_op_bind_uniq equiv invent (a := inst .write (model.val v γ))
      (fun π hπ _ => r.supports_den γ π hπ) rfl
  · exact Machine.out_op_bind_uniq equiv invent (a := inst .free (model.val v γ))
      (fun π hπ _ => r.supports_den γ π hπ) rfl

theorem alloc_new (v : Tm sig .pure Γ (.base .val)) (r : RTm model (.base .loc :: Γ) z .reg) :
    AgreeReg (.op Op.alloc v r) (.new r) P := by
  intro γ _ _ _ w _
  let a := inst .alloc (model.val v γ)
  let b : model.sig.Act := ⟨.inr .new, PUnit.unit⟩
  have eq := (Machine.outIs_op (M := model.M) (w := w) (a := a) (O := newSet w) rfl).out_eq
    (Machine.outIs_op (M := model.M) (w := w) (a := b) rfl)
  exact Machine.out_bind_congr (X := ℕ) (c := Tree.op a) (c' := Tree.op b) equiv invent
    (Tree.supports_op (supp_supports a))
    (Tree.supports_op (supp_supports b)) (funSupports_cont r γ id (fun _ _ => rfl)) eq

theorem alloc_write (v v' : Tm sig .pure Γ (.base .val))
    (u : Tm sig .pure (.base .loc :: Γ) (sig.esrc Op.write))
    (r : RTm model (.base .loc :: Γ) z .reg) :
    AgreeReg (.op Op.alloc v (.op Op.write u r.wk)) (.op Op.alloc v' r) P :=
  (alloc_new v _).trans ((AgreeReg.new equivariant noInvent w1 (unit_step (.inl rfl) u r)).trans
    (alloc_new v' r).symm)

theorem alloc_free (v : Tm sig .pure Γ (.base .val)) (r : RTm model Γ z .reg) :
    AgreeReg (.op Op.alloc v (.op Op.free (.var .z) r.wk.wk)) r P :=
  (alloc_new v _).trans ((AgreeReg.new equivariant noInvent w1 (unit_step (.inr rfl) _ r.wk)).trans
    (AgreeReg.newDiscard equivariant noInvent w1 r P))

theorem havoc_emp (r : RTm model Γ z .reg) : AgreeReg (RTm.havoc .emp r) r P :=
  (AgreeReg.exhaleInhale equivariant noInvent w1 (P := .emp) (F := .top)
    (fun _ => Set.subsingleton_singleton) r).conseq
    (fun _ w _ => ⟨emp, w, rfl, Set.mem_univ _, join_comm (join_emp _)⟩)

theorem write_refill (v : Tm sig .pure Γ (sig.esrc .write)) (r : RTm model Γ z .reg) :
    AgreeReg (.op Op.write v r.wk) (RTm.havoc .emp r) P :=
  (unit_step (.inl rfl) v r).trans (havoc_emp r).symm

private theorem emp_det (γ : model.env Γ) :
    ((Assn.emp : Assn model (.unit :: Γ)).fam γ).Determinate := by
  rintro w u p v q x y a b rfl rfl
  exact ⟨rfl, join_cancel a b⟩

theorem free_exhale (v : Tm sig .pure Γ (.base .loc)) (r : RTm model Γ z .reg) :
    AgreeReg (.op Op.free v r.wk) (.exhale .unit .emp r.wk) P := by
  refine (unit_step (.inr rfl) v r).trans ?_
  intro γ _ _ _ w _
  simp only [RTm.den, r.den_wk (A := .unit) γ]
  let q := (Assn.emp : Assn model (.unit :: Γ)).fam γ
  let a : model.sig.Act := ⟨.inr (.exhale .unit), q⟩
  have he : model.M.step a w = some {Res.mk ∅ (PUnit.unit, w)} := by
    change orFault (exhaleSet q w) = _
    rw [exhaleSet_eq (emp_det γ) (join_emp w) (e := PUnit.unit) rfl w1]
    simp [orFault]
    rfl
  exact (Machine.out_op_bind_uniq equiv invent (a := a) (fun π hπ _ => r.supports_den γ π hπ) he).symm

theorem read_observe (v : Tm sig .pure Γ (.base .loc)) (r : RTm model (.base .val :: Γ) z .reg) :
    AgreeReg (.op Op.read v r) (.observe (.base BaseType.val) .emp r) P := by
  intro γ _ _ _ w _
  let q := (Assn.emp : Assn model (.base .val :: Γ)).fam γ
  let a : model.sig.Act := ⟨.inr (.observe (.base BaseType.val)), q⟩
  have he : model.M.step a w = some {Res.mk ∅ (PUnit.unit, w)} := by
    change orFault (observeSet q w) = _
    rw [observeSet_eq (𝓟 := q) (by unfold Fam.Functional; intros; rfl) (join_emp w) (e := PUnit.unit) rfl w1]
    simp [orFault]
    rfl
  have hd := funSupports_cont r γ id (fun _ _ => rfl)
  exact (Machine.out_op_bind_uniq equiv invent (a := inst .read (model.val v γ)) hd rfl).trans
    (Machine.out_op_bind_uniq equiv invent (a := a) hd he).symm

private theorem inhale_emp (r : RTm model Γ z .reg) : AgreeReg (.inhale .unit .emp r.wk) r P := by
  intro γ _ _ _ w _
  simp only [RTm.den, r.den_wk (A := .unit) γ]
  let q := (Assn.emp : Assn model (.unit :: Γ)).fam γ
  let a : model.sig.Act := ⟨.inr (.inhale .unit), q⟩
  have he : model.M.step a w = some {Res.mk ∅ (PUnit.unit, w)} := by
    change some (inhaleSet q w) = _
    congr 1
    have hs : supp (𝔸 := ℕ) (PUnit.unit, (emp : State)) = ∅ := by
      rw [supp_prod, supp_unit, supp_state, Finset.union_empty]
    ext o
    constructor
    · rintro ⟨⟨⟩, p, u, rfl, j, _, rfl⟩
      rw [join_func j (join_emp w), hs, Finset.empty_sdiff]
      rfl
    · rintro rfl
      exact ⟨PUnit.unit, emp, w, rfl, join_emp w, by simp [hs], by rw [hs, Finset.empty_sdiff]; rfl⟩
  exact Machine.out_op_bind_uniq equiv invent (a := a) (fun π hπ _ => r.supports_den γ π hπ) he

theorem alloc_inhale (v : Tm sig .pure Γ (.base .val)) (r : RTm model (.base .loc :: Γ) z .reg) :
    AgreeReg (.op Op.alloc v r) (.new (.inhale .unit .emp r.wk)) P :=
  (alloc_new v r).trans (AgreeReg.new equivariant noInvent w1 (inhale_emp r).symm)

end SSA.PrimitiveExchange.Proofs
