module

public import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Caller

/-! An escaping pointer behind a unit observation that forgets the
contents of its storage cell. The producer itself cannot be retyped. -/

public section

namespace SSA.BasePreservation.ChangeExits.Proofs
open Ref SSA.Std BaseStructure Escape SepAlg RecordSaturation
open Coarse (inspect points Data)
open Weakening (ptr load)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

private theorem remove_unit (x : Var Γ Addr) : Edit (inspect N x) (load x) := by
  have h := Edit.unit ((points N x).wk) (load (𝔸 := N) (.s x))
  simpa only [inspect, load, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id, Subst.lift,
    Tm.up_pure, Tm.wk, Tm.ren, Ren.wk, Data] using h

private theorem points_lift (σ : Subst Γ Δ) :
    (points N (.z : Var (Addr :: Γ) Addr)).substS σ.lift = points N .z := by
  apply Assn.ext
  rintro ⟨δ, x⟩
  change (points N .z).sat ((model N).substEnv σ.lift (δ, x)) = _
  rw [Model.substEnv_lift]
  ext w
  simp only [Coarse.points_at, Model.var]

private theorem inspect_lift (σ : Subst Γ Δ) :
    (inspect N (.z : Var (Addr :: Γ) Addr)).subst σ.lift = inspect N .z := by
  rw [inspect, RTm.subst, Assn.substS_wk, points_lift]
  simp only [inspect, load, RTm.subst, Tm.subst, Subst.lift, Tm.up_pure, Tm.wk, Tm.ren]
  rfl

theorem stored (x : Var Γ Addr) :
    Edit (.op .alloc (ptr x) (inspect N .z)) (Weakening.storeLoad x) := by
  apply Edit.alloc _ _ (remove_unit .z)
  apply allocation _ (remove_unit .z)
  intro Θ σ
  let K : LTyR (model N) Θ (.arr Data) := .arr Data .top .one
  have hp : (allocSpec.postAt ((ptr x).subst σ) .unit).Entails (points N .z) := by
    rintro ⟨γ, y⟩ w hw
    change w = Heap.single y ((model N).val ((ptr x).subst σ) γ) at hw
    rw [Model.val_subst, Weakening.val_ptr] at hw
    exact (Coarse.points_at _ _ _).mpr ⟨_, hw⟩
  refine ⟨K, .detNb, ?_⟩
  rw [inspect_lift]
  exact .forgetReg ((Coarse.inspect_iff .z hp).mpr (fun _ _ _ => trivial))

theorem observed : Edit (Coarse.issue N []) (Weakening.code N) :=
  .new (stored .z)

theorem observed_call (u : Parameters.Call (Coarse.code N) Δ) {d e : Fx}
    (hl : Proven (u.site d e).left) (hr : Proven (u.site d e).right) :
    Proven (u.site d e).equation :=
  call u observed Coarse.certificate hl hr

theorem observed_iff (u : Parameters.Call (Coarse.code N) Δ) :
    Proven (u.site .none .none).equation ↔
      Proven (u.site .none .none).left ∧ Proven (u.site .none .none).right := by
  exact ⟨fun e => Endpoints.region (S := specs N) (fun _ _ _ _ h => h) e,
    fun h => observed_call u h.1 h.2⟩

theorem generated_iff (u : Parameters.Call (Generation.Test.code N) Δ) :
    Proven (u.site .none .none).equation ↔
      Proven (u.site .none .none).left ∧ Proven (u.site .none .none).right := by
  exact ⟨fun e => Endpoints.region (S := specs N) (fun _ _ _ _ h => h) e,
    fun h => call u (.pick (.same _)) Generation.Test.certificate h.1 h.2⟩

end SSA.BasePreservation.ChangeExits.Proofs
