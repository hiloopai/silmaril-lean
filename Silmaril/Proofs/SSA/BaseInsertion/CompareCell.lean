module

public import Silmaril.SSA.BaseInsertion.Defs

/-!
# Keeping the cell on a match

Total read and conditional exhale in Neel Krishnaswami's base calculus.
After allocation the contents can be named by an existential witness.
A name generated in that context must differ from the stored value.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Total.Proofs
open Nom Ref SepAlg SSA.Std BaseStructure Weakening
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

abbrev V (Γ : Ctx sig) := Tm sig .pure Γ value
abbrev Addr (Γ : Ctx sig) := Tm sig .pure Γ loc
abbrev number (Γ : Ctx sig) : V Γ := .pop (SPOp.num 0) .unit
abbrev fixed (Q : Assn (model N) []) : Assn (model N) Γ :=
  Q.map (fun _ => PUnit.unit) (fun _ _ => rfl)

abbrev target (Q : Assn (model N) []) : LTyR (model N) Γ finish :=
  .arr .unit (fixed Q) .one

theorem wk_val {A C : sig.Ty} (v : Tm sig .pure Γ A) (γ : (model N).env Γ) (a : (model N).ty C) :
    (model N).val v.wk (γ, a) = (model N).val v γ := by
  rw [Tm.wk, Model.val_ren, Model.renEnv_wk]

private theorem precise (l : Addr Γ) (x y : V Γ) :
    ∀ γ, ((release N l x y).wk (A := .unit)).fam γ |>.Determinate := by
  rintro γ w p q p' q' u v h k e f
  change (if _ then q = emp else q = _) at e
  change (if _ then q' = emp else q' = _) at f
  have eq : q = q' := by split at e <;> split at f <;> first | contradiction | exact e.trans f.symm
  subst q'
  exact ⟨rfl, join_cancel h k⟩

private def live (P : Assn (model N) Γ) : Assn (model N) Γ :=
  ⟨fun γ => {w | w = emp ∧ ∃ u, u ∈ P.sat γ}, by
    rintro π γ _ ⟨rfl, u, h⟩
    exact ⟨NomSepAlg.smul_emp π, _, P.smul_mem π γ u h⟩⟩

abbrev compareFx := Fx.one.both (Fx.detNb.both Fx.one)

theorem compare_type (sp : Spec (model N) .alloc) (l : Addr Γ) (x e : V Γ)
    (P : Assn (model N) Γ) (Q : Assn (model N) [])
    (h : ∀ γ w, w ∈ P.sat γ → w ∈ (pt l e).sat γ ∧
      (if (model N).val x γ = (model N).val e γ then w else emp) ∈ Q.sat PUnit.unit) :
    Der (withAlloc sp) (HeapTypicality.effects N)
      (.reg .tot (target Q) (compareCell N l x) P compareFx) := by
  refine .conseq (.op (Sg := withAlloc sp) (𝓔 := HeapTypicality.effects N) (f := .read)
    (F := live P) (ε := Fx.detNb.both Fx.one) l e ?_)
    (fun γ w hw => ⟨w, emp, (h γ w hw).1, ⟨rfl, _, hw⟩, join_emp _⟩)
  refine .conseq (.exhale (𝓔 := HeapTypicality.effects N) (F := fixed Q) (ε := Fx.one)
    .unit (precise _ _ _) (.conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ h => h.1))) ?_
  rintro ⟨γ, a⟩ w ⟨p, q, ⟨ha, hp⟩, ⟨rfl, u, hu⟩, hj⟩
  change a = (model N).val e γ at ha
  change p = Heap.single ((model N).val l γ) ((model N).val e γ) at hp
  obtain ⟨he, hout⟩ := h γ u hu
  have eq : u = p := he.trans hp.symm
  rw [eq] at hout
  rw [join_func hj (join_emp p)]
  have take (z : Heap N) : z ∈ ((release N l.wk x.wk (.var .z)).wk.subst .unit).sat (γ, a) ↔
      (if (model N).val x γ = (model N).val e γ then z = emp else z = p) := by
    change (if (model N).val x.wk (γ, a) = (model N).val (Γ := value :: Γ) (.var .z) (γ, a)
      then z = emp else z = Heap.single ((model N).val l.wk (γ, a)) ((model N).val (.var .z) (γ, a))) ↔ _
    rw [wk_val, wk_val]
    simp only [Model.val, Model.var, ha, hp]
  by_cases hm : (model N).val x γ = (model N).val e γ
  · rw [ite_eq_left hm] at hout
    exact ⟨emp, p, (take _).mpr (by rw [ite_eq_left hm]), hout, join_comm (join_emp _)⟩
  · rw [ite_eq_right hm] at hout
    exact ⟨p, emp, (take _).mpr (by rw [ite_eq_right hm]), hout, join_emp _⟩

theorem compare_subst (l : Addr Γ) (x : V Γ) (σ : Subst Γ Δ) :
    (compareCell N l x).subst σ = compareCell N (l.subst σ) (x.subst σ) := by
  simp only [compareCell, RTm.subst, Tm.subst]
  congr 2
  refine Assn.ext fun ⟨⟨γ, y⟩, u⟩ => ?_
  simp only [Assn.substS, Assn.map, Assn.wk, release]
  rw [Model.substEnv_lift, Model.substEnv_lift]
  simp only [Model.val, Model.var]
  rw [wk_val, wk_val, wk_val, wk_val, Model.val_subst, Model.val_subst]

theorem compare_ren (l : Addr Γ) (x : V Γ) (ρ : Ren Γ Δ) :
    (compareCell N l x).ren ρ = compareCell N (l.ren ρ) (x.ren ρ) := by
  rw [← subst_ofRen, compare_subst, Tm.subst_ofRen, Tm.subst_ofRen]

private theorem compare_any (sp : Spec (model N) .alloc) (l : Addr Γ) (x : V Γ) :
    Der (withAlloc sp) (HeapTypicality.effects N)
      (.reg .tot (target .top) (compareCell N l x) (ptAny l) compareFx) := by
  have h := compare_type sp l.wk x.wk (.var .z) (pt l.wk (.var .z)) .top
    (fun _ _ hw => ⟨hw, trivial⟩)
  have d := Der.exReg (r := compareCell N l x) (A := value) (P := pt l.wk (.var .z))
    (Sg := withAlloc sp) (𝓔 := HeapTypicality.effects N) (m := .tot) (L := target .top)
    (ε := compareFx) (by rw [RTm.wk, compare_ren]; exact h)
  refine .conseq d ?_
  rintro γ w ⟨v, hv⟩
  refine ⟨v, ?_⟩
  change w = Heap.single ((model N).val (Γ := value :: Γ) l.wk (γ, v)) ((model N).val (Γ := value :: Γ) (.var .z) (γ, v))
  rw [wk_val]
  simpa only [Model.val, Model.var] using hv

abbrev allocFx := Fx.detNb.both compareFx

theorem allocate_type (x : V Γ) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .tot (target .top) (allocate N x) .emp allocFx) := by
  refine .conseq (.op (𝓔 := HeapTypicality.effects N) (Sg := Weakening.specs N) (f := .alloc)
    (F := .emp) (ε := compareFx) (number Γ) .unit ?_) (fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩)
  refine .conseq (compare_any alloc (.var .z) x.wk) ?_
  rintro γ w ⟨p, _, hp, rfl, hj⟩
  rw [join_func hj (join_emp p)]
  change ∃ b, p = Heap.single ((model N).val (.var .z) γ) b
  simp only [Model.val, Model.var]
  exact hp.elim (fun h => ⟨_, h⟩) (fun ⟨_, h⟩ => ⟨_, h⟩)

theorem allocate_subst (x : V Γ) (σ : Subst Γ Δ) :
    (allocate N x).subst σ = allocate N (x.subst σ) := by
  simp only [allocate, RTm.subst, compare_subst, Tm.subst_wk, Tm.subst, Subst.lift, Tm.up_pure]

abbrev after (N : Type) [DecidableEq N] [Infinite N] (l : Addr Γ) : RTm (model N) Γ finish .reg :=
  .new (compareCell N l.wk (ptr .z))

private theorem after_wk (l : Addr Γ) {A : sig.Ty} :
    (after N l).wk (A := A) = after N l.wk := by
  simp only [after, RTm.wk, RTm.ren, compare_ren, Tm.ren_wk, ptr, Tm.ren, Ren.lift]

private theorem fresh_diff (γ : (model N).env Γ) (a : N) (e : V Γ)
    (ha : Disjoint (supp (𝔸 := N) a) (supp γ)) :
    Val.name a ≠ (model N).val e γ := by
  intro he
  have hs := supp_val e γ
  rw [← he, Val.supp_name] at hs
  rw [Nom.supp_name] at ha
  exact Finset.disjoint_left.mp ha (Finset.mem_singleton_self a) (hs (Finset.mem_singleton_self a))

private theorem after_known (l : Addr Γ) (e : V Γ) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .tot (target .emp) (after N l) (pt l e) allocFx) := by
  refine .new (𝓔 := HeapTypicality.effects N) (ε := compareFx)
    (compare_type alloc l.wk (ptr .z) e.wk ((pt l e).wk.and .fresh) .emp ?_)
  rintro ⟨γ, a⟩ w ⟨hp, ha⟩
  have ne := fresh_diff γ a e ha
  change w = Heap.single ((model N).val l.wk (γ, a)) ((model N).val e.wk (γ, a)) ∧ _
  rw [wk_val, wk_val, val_ptr]
  simp only [Model.var, ne, ite_false]
  exact ⟨hp, rfl⟩

private theorem after_type (l : Addr Γ) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .tot (target .emp) (after N l) (ptAny l) allocFx) := by
  have h := after_known (N := N) l.wk (.var .z)
  have d := Der.exReg (r := after N l) (A := value) (P := pt l.wk (.var .z))
    (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N) (m := .tot) (L := target .emp)
    (ε := allocFx) (by rw [after_wk]; exact h)
  refine .conseq d ?_
  rintro γ w ⟨v, hv⟩
  refine ⟨v, ?_⟩
  change w = Heap.single ((model N).val (Γ := value :: Γ) l.wk (γ, v)) ((model N).val (Γ := value :: Γ) (.var .z) (γ, v))
  rw [wk_val]
  simpa only [Model.val, Model.var] using hv

abbrev reordered (N : Type) [DecidableEq N] [Infinite N] : RTm (model N) [] finish .reg :=
  .op .alloc (number []) (after N (.var .z))

theorem reordered_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .tot (target .emp) (reordered N) .emp (Fx.detNb.both allocFx)) := by
  refine .conseq (.op (𝓔 := HeapTypicality.effects N) (Sg := Weakening.specs N) (f := .alloc)
    (F := .emp) (ε := allocFx) (number []) .unit ?_) (fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩)
  refine .conseq (after_type (.var .z)) ?_
  rintro γ w ⟨p, _, hp, rfl, hj⟩
  rw [join_func hj (join_emp p)]
  change ∃ b, p = Heap.single ((model N).val (.var .z) γ) b
  simp only [Model.val, Model.var]
  exact hp.elim (fun h => ⟨_, h⟩) (fun ⟨_, h⟩ => ⟨_, h⟩)

end SSA.BaseInsertion.Total.Proofs
