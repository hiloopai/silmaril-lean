module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Outer
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Separate

/-! Both real layouts are unchanged by the interpretation of locks. -/

public section
noncomputable section
namespace SSA.HeapTest.Locks

open Ref SSA.Std Nom SepAlg
open Silmaril.SSA.RestrictiveExits Outer Partial Uniform
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N]
local notation "T" => thr N
local notation "D" => Outer.Der (specs N) (eff N) (ax N) withoutForkCancellation

theorem real {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy} (t : LTm sig Γ l p) (γ : (model N).env Γ) :
    test (t.emb T) γ = HeapTest.test (t.emb T) γ := by
  induction t <;> simp only [LTm.emb, test, HeapTest.test, *]

theorem start {P : CAssn T []} {w : Heap N} (h : stPart T w ∈ P.sat ()) :
    ∃ s, At (Γ := []) () emp (P.sat ()) s := by
  obtain ⟨D₀⟩ := World.initial (𝔸 := N)
  let F := supp (𝔸 := N) (stPart T w)
  let E : World N := ⟨D₀.names ∪ ↑F, D₀.within.mono Set.subset_union_left,
    (D₀.outside.sdiff F.finite_toSet).mono (by intro x t j; exact j.elim t.1 t.2)⟩
  exact ⟨(E, w), ⟨emp, .none, emp⟩, ⟨rfl, emp, .nil, join_emp _⟩,
    knows_unit (), Set.subset_union_right, _, h, join_emp _⟩

theorem separate {P : CAssn T []} {w : Heap N} (h : stPart T w ∈ P.sat ()) :
    ¬ D (.eqReg true .top (Scheduler.one.emb T) (Scheduler.two.emb T) P) := by
  intro d
  obtain ⟨s, i⟩ := start h
  have e := (sound d rfl () emp s i).2
  rw [real, real] at e
  exact unmarked s (e ▸ marked s)

theorem labels {P : CAssn T []} {w : Heap N} (h : stPart T w ∈ P.sat ()) (φ : Fx) :
    ¬ D (.eqLab true .top ((suspend Scheduler.one).emb T)
        ((suspend Scheduler.two).emb T) (.arr .unit P.wk φ)) := by
  intro d
  obtain ⟨s, i⟩ := start h
  have e := (sound d rfl () emp () s ⟨knows_unit (), i⟩).2
  simp only [suspend, LTm.emb, LTm.wk, LTm.emb_ren, test, test_ren, real] at e
  exact unmarked s (e ▸ marked s)

end SSA.HeapTest.Locks
