module

public import Silmaril.Proofs.SSA.BasePreservation.Coarse.Probe
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! Exact outcomes on singletons give the alternative-heap tests. -/

public section

namespace SSA.BasePreservation.Coarse.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}

open scoped ProdAlg
open Weakening (ptr load)

variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r : RTm (model N) Γ l .reg} {γ : (model N).env Γ} {w : Heap N}
  {H : EffAlg (model N)} {ε : H.E Γ}

private theorem exits (h : Proven (.reg .tot L r P Fx.detNb)) (hw : w ∈ P.sat γ) (S : Finset N) :
    ∃ B x u, (model N).M.Exits (r.den γ) w B x u ∧ Disjoint B S ∧ u ∈ L.at γ x := by
  have ht := sound h γ
  have hb := (ht.2 .nb trivial).1 w hw emp w (join_emp w)
  rcases hb.2.1 with hd | ⟨_, _, _, _, hx, _⟩
  · exact ((ht.1.2 w hw emp w (join_emp w)).1 hd).elim
  obtain ⟨B, x, u, he, _, hf⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    (S ∪ supp γ)
  obtain ⟨q, hj, hq⟩ := ht.triple.exits (L.supports_post γ) hw (join_emp w) he
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hf.mono_right Finset.subset_union_right)
  rw [join_func hj (join_emp q)] at he
  exact ⟨B, x, q, he, hf.mono_right Finset.subset_union_left, hq⟩

/-- Name the stored value by a fresh variable in the proof of the run. -/
private theorem loads (x : Var Γ Addr) (γ : (model N).env Γ) (y : Val N) :
    Clears (load x) γ (Heap.single ((model N).var x γ) y) y := by
  let P : Assn (model N) (Data :: Γ) := pt (.var (.s x)) (.var .z)
  let X : Assn (model N) (Data :: Data :: Γ) := (Assn.eqTop (.var .z)).and .emp
  have h : Proven (.reg .tot (.arr Data X .one) (load (.s x)) P Fx.detNb) := by
    apply toDer
    apply read_cell
    intro δ w hw
    refine ⟨(model N).val (.var .z) δ, ?_, rfl, rfl⟩
    simpa only [P, pt, Set.mem_ofPred_eq, Model.val] using hw
  have hp : Heap.single ((model N).var x γ) y ∈ P.sat (γ, y) := by
    simp only [P, pt, Set.mem_ofPred_eq, Model.val, Model.var]
  intro S
  obtain ⟨B, a, u, he, hd, hq⟩ := exits h hp S
  change a = (model N).val (Γ := Data :: Γ) (.var .z) (γ, y) ∧ u = emp at hq
  simp only [Model.val, Model.var] at hq
  rw [hq.1, hq.2] at he
  change (model N).M.Exits (((load (𝔸 := N) x).wk (A := Data)).den (γ, y)) _ B y emp at he
  rw [RTm.den_wk] at he
  exact ⟨B, he, hd⟩

theorem test_inspect (x : Var Γ Addr) (hw : w ∈ (points N x).sat γ) (y : N) :
    Probe (inspect N x) γ w (Val.name y) := by
  refine .obs ?_ ?_ ?_
  · intro p f hp j
    obtain ⟨a, rfl⟩ := (points_at x γ p).mp hp
    obtain ⟨b, rfl⟩ := (points_at x γ w).mp hw
    exact (of_join_single (join_comm j)).2.2.2.trans
      (of_join_single (join_comm (join_emp (Heap.single ((model N).var x γ) (.name b))))).2.2.2.symm
  · refine ⟨_, (points_at x γ _).mpr ⟨y, rfl⟩, ?_⟩
    have h := loads (Γ := .unit :: Γ) (.s x) (γ, ()) (.name y)
    simp only [Model.var] at h
    exact h
  · obtain ⟨B, z, _, he, _, rfl⟩ := exits (toDer (inspection (X := .emp) x (fun _ _ => rfl))) hw ∅
    exact ⟨B, z, he⟩

theorem test_issue (γ : (model N).env Γ) (y : N) : Probe (issue N Γ) γ emp (Val.name y) := by
  refine .new (fun a => .alloc (fun b => test_inspect .z ?_ y))
  refine (points_at _ _ _).mpr ⟨a, ?_⟩
  simp only [Weakening.val_ptr, Model.var]

theorem inspect_exit {L : LTyR (model N) Γ (.arr Data)} {x : Var Γ Addr}
    (h : Der (specs N) H (.reg μ L (inspect N x) P ε)) (hp : w ∈ P.sat γ)
    (hw : w ∈ (points N x).sat γ) (y : N) : emp ∈ L.at γ (Val.name y) :=
  necessary h hp (test_inspect x hw y)

theorem issue_exit {L : LTyR (model N) Γ (.arr Data)} (σ : Subst Δ Γ)
    (h : Der (specs N) H (.reg μ L ((issue N Δ).subst σ) P ε)) (hp : emp ∈ P.sat γ) (y : N) :
    emp ∈ L.at γ (Val.name y) :=
  necessary h hp (probe_subst (test_issue _ y) σ γ rfl)

end SSA.BasePreservation.Coarse.Proofs
