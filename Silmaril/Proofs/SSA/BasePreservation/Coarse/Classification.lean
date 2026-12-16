module

public import Silmaril.Proofs.SSA.BasePreservation.Coarse.Outcomes

/-! Sharp exits for the observed cell and the escaping pointer. -/

public section

namespace SSA.BasePreservation.Coarse.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}

open scoped ProdAlg
open Weakening (ptr load)
variable {X : Assn (model N) (Data :: Γ)} {P : Assn (model N) Γ}
  {H : EffAlg (model N)} {μ : Mode} {ε : H.E Γ}

theorem inspect_iff (x : Var Γ Addr) (hp : P.Entails (points N x)) :
    Proven (.reg .tot (.arr Data X .one) (inspect N x) P Fx.detNb) ↔
      ∀ γ, (P.sat γ).Nonempty → ∀ y, emp ∈ X.sat (γ, Val.name y) := by
  constructor
  · rintro h γ ⟨w, hw⟩ y
    exact inspect_exit h hw (hp γ hw) y
  · exact fun h => toDer (inspection_on x hp h)

theorem reverse (N : Type) [DecidableEq N] [Infinite N] :
    let P := pt (.var (.z : Var [Addr] Addr)) (ptr .z)
    let Q := (points N (.z : Var [Addr] Addr)).wk (A := .unit)
    let r := load (𝔸 := N) (.s .z : Var [.unit, Addr] Addr)
    let L := LTyR.arr Data (Weakening.result N) .one
    (∀ γ, (Q.fam γ).Functional) ∧ P.Entails (enabled Q .unit) ∧
      Proven (.reg .tot L (r.subst₁ .unit) P Fx.detNb) ∧
      ∀ (H : EffAlg (model N)) μ ε, ¬ Der (specs N) H (.reg μ L (.observe .unit Q r) P ε) := by
  intro P Q r L
  have hp : P.Entails (points N .z) := by
    intro γ w hw
    refine (points_at _ _ _).mpr ⟨γ.2, ?_⟩
    simpa only [P, pt, Set.mem_ofPred_eq, Weakening.val_ptr, Model.val, Model.var] using hw
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun γ w h => ⟨w, emp, hp γ h, trivial, join_emp w⟩, ?_, ?_⟩
  · rw [show r.subst₁ .unit = load .z from load_unit _]
    apply toDer
    apply read_cell
    rintro ⟨γ, a⟩ w hw
    refine ⟨.name a, ?_, (Weakening.result_iff _ _ _).mpr ⟨rfl, rfl⟩⟩
    simpa only [P, pt, Set.mem_ofPred_eq, Weakening.val_ptr, Model.val, Model.var] using hw
  · intro H μ ε h
    obtain ⟨a⟩ := Infinite.nonempty N
    obtain ⟨y, hy⟩ := exists_ne a
    let γ : (model N).env [Addr] := ((), a)
    have hw : Heap.single a (.name a) ∈ P.sat γ := by
      simp only [P, pt, Set.mem_ofPred_eq, Weakening.val_ptr, Model.val, Model.var, γ]
    have he := inspect_exit (x := .z) h hw (hp γ hw) y
    exact hy (Val.name.inj ((Weakening.result_iff a _ _).mp he).1)

private theorem original (σ : Subst [] Γ) :
    Proven (.reg .tot (.arr Data ((freshExit (Weakening.result N)).substS σ.lift) .one)
      ((issue N []).subst σ) .emp Fx.detNb) := by
  have e := (covered_of_noReplace (regular_insert (total (N := N)) trivial)).substitute σ
  simp only [Parameters.Code.typing, code, subst, csubst] at e
  exact e

theorem issue_iff (σ : Subst [] Γ) :
    Proven (.reg .tot (.arr Data X .one) ((issue N []).subst σ) .emp Fx.detNb) ↔
      ∀ γ y, emp ∈ X.sat (γ, Val.name y) := by
  refine ⟨fun h γ y => issue_exit σ h (γ := γ) rfl y,
    fun h => .narrowReg (original σ) (.arr ?_ (Fx.le_refl _))⟩
  rintro ⟨γ, x⟩ w hw
  change w ∈ (freshExit (Weakening.result N)).sat ((model N).substEnv σ.lift (γ, x)) at hw
  rw [Model.substEnv_lift] at hw
  obtain ⟨y, _, hy⟩ := (freshExit_iff _ _ _).mp hw
  obtain ⟨rfl, rfl⟩ := (Weakening.result_iff y x w).mp hy
  exact h γ y

private theorem fresh_at (σ : Subst [] Γ) (γ : (model N).env Γ) (y : N) :
    emp ∈ (freshExit ((Weakening.result N).substS σ.lift.lift)).sat (γ, Val.name y) ↔ y ∉ supp γ := by
  rw [freshExit_iff]
  have eq (a : N) : emp ∈ ((Weakening.result N).substS σ.lift.lift).sat ((γ, a), Val.name y) ↔ y = a := by
    change emp ∈ (Weakening.result N).sat ((model N).substEnv σ.lift.lift ((γ, a), Val.name y)) ↔ _
    rw [Model.substEnv_lift, Model.substEnv_lift]
    rw [show (model N).substEnv σ γ = PUnit.unit from rfl, Weakening.result_iff]
    exact ⟨fun h => Val.name.inj h.1, fun h => ⟨congrArg Val.name h, rfl⟩⟩
  simp only [eq, exists_eq_right']

theorem visible (σ : Subst [] Γ)
    (h : Der (specs N) H (.reg μ (.arr Data (freshExit ((Weakening.result N).substS σ.lift.lift)) .one)
      ((issue N []).subst σ) .emp ε)) (γ : (model N).env Γ) : supp (𝔸 := N) γ = ∅ := by
  apply Finset.subset_empty.mp
  intro y hy
  exact ((fresh_at σ γ y).mp (issue_exit σ h rfl y) hy).elim

theorem target_iff (σ : Subst [] Γ) :
    Proven (.reg .tot (.arr Data (freshExit ((Weakening.result N).substS σ.lift.lift)) .one)
      ((issue N []).subst σ) .emp Fx.detNb) ↔ ∀ γ : (model N).env Γ, supp (𝔸 := N) γ = ∅ := by
  refine ⟨visible σ, fun h => (issue_iff σ).mpr fun γ y => (fresh_at σ γ y).mpr ?_⟩
  rw [h γ]
  exact Finset.notMem_empty _

theorem last_iff (a : Parameters.Call (code N) Γ) {d e : Fx}
    (hl : Proven (a.site d e).left) (hr : Proven (a.site d e).right) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace (a.site d e).equation ↔
      ∀ γ : (model N).env Γ, supp (𝔸 := N) γ = ∅ := by
  rw [Generation.last_iff _ hl hr]
  exact ⟨fun ⟨_, _, h⟩ => visible a.args h, fun h => ⟨.detNb, trivial, (target_iff a.args).mpr h⟩⟩

private theorem relay (Γ : Ctx sig) :
    let s := (forward N Γ).site .detNb .none
    Proven s.left ∧ Proven s.right := by
  intro s
  let h := original (N := N) (forward N Γ).args
  constructor
  · refine .sletReg (M := .arr Data .top .one)
      (.lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (.app .stoup (.var .z) (Fx.le_refl _)))
      (.conseq (.narrowReg (.forgetReg h) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) ?_)
    rintro _ w ⟨_, _, rfl, rfl, hj⟩
    exact join_func hj (join_emp emp)
  · refine .subEffectReg (𝓔 := HeapTypicality.effects N)
      (ε := Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one))) ?_ (Fx.le_none _)
    refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit ?_ ?_
    · rintro _ _ _ _ _ _ _ _ h j rfl rfl
      exact ⟨rfl, join_cancel h j⟩
    · refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one)
        (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ?_)
      exact .conseq (.app .stoup (.var .z) (Fx.le_refl _)) (fun _ _ _ => trivial)

theorem forward_last (Γ : Ctx sig) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace ((forward N Γ).site .detNb .none).equation ↔
      ∀ γ : (model N).env Γ, supp (𝔸 := N) γ = ∅ :=
  last_iff _ (relay Γ).1 (relay Γ).2

private theorem fw_subst (σ : Subst Γ Δ) : (forward N Γ).subst σ = forward N Δ := by
  unfold Parameters.Call.subst forward
  congr 1
  · funext A x; cases x
  · simp only [RTm.subst, Tm.subst, Tm.up_pure, Subst.lift, code]

theorem weaken (A : sig.Ty) :
    let j := ((forward N []).site .detNb .none).equation
    Step (specs N) (HeapTypicality.effects N) Proven .replace j ∧ Proven (wk A j) ∧
      (Step (specs N) (HeapTypicality.effects N) Proven .replace (wk A j) ↔
        ∀ γ : (model N).env [A], supp (𝔸 := N) γ = ∅) := by
  intro j
  refine ⟨(forward_last []).mpr Weakening.empty_support, ?_⟩
  unfold j
  have e := (forward N []).equation_subst (Subst.ofRen (Ren.wk (A := A))) Fx.detNb Fx.none
  rw [fw_subst] at e
  have eq := (wk_subst ((forward N []).site .detNb .none).equation A).symm.trans e
  rw [eq]
  exact ⟨forward_eq _, forward_last _⟩

private theorem address : ¬ ∀ γ : (model N).env [Addr], supp (𝔸 := N) γ = ∅ := by
  intro h
  obtain ⟨x⟩ := Infinite.nonempty N
  have he := h ((), x)
  rw [supp_cons (I := model N) (Γ := []) (A := Addr) () x, supp_name] at he
  exact Finset.notMem_empty x (he ▸ Finset.mem_union_right _ (Finset.mem_singleton_self x))

theorem no_last (a : Parameters.Call (code N) [Addr]) {d e : Fx} :
    ¬ Step (specs N) (HeapTypicality.effects N) Proven .replace (a.site d e).equation := by
  intro he
  obtain ⟨_, _, h⟩ := Generation.necessary _ he
  exact address (visible a.args h)

theorem no_certificate : ¬ Producer (Weakening.result N) (issue N []) .emp := by
  intro h
  let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
  obtain ⟨_, _, he⟩ := producer_exit σ (code N).exactPre h
  exact address (visible σ he)

end SSA.BasePreservation.Coarse.Proofs
