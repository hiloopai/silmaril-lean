module

public import Silmaril.Proofs.SSA.BasePreservation.Invariant.Necessary
import Silmaril.Proofs.SSA.BasePreservation.Invariant.RoundTrip

/-! Apply the observation test to a single stoup β step. -/

public section

namespace SSA.BasePreservation.Invariant.Proofs

open Nom Ref SSA.Std SepAlg
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ}
  {γ : (model N).env Γ} {w : Heap N} {ε : Fx}

omit [Infinite N] in
private theorem single_ne (x : N) : Heap.single x (.num 0) ≠ emp := by
  intro e
  have h := mem_dom_single x (.num 0)
  rw [e] at h
  exact Finset.notMem_empty _ h

private theorem exits (d : Der (specs N) (HeapTypicality.effects N) (.reg .tot L r P ε))
    (h : ε.nb) (hw : w ∈ P.sat γ) : ∃ B x u, (model N).M.Exits (r.den γ) w B x u := by
  have H := sound d γ
  have hb := (H.2 .nb h).1 w hw emp w (join_emp w)
  rcases hb.2.1 with hdiv | ⟨_, B, x, u, he, _⟩
  · exact ((H.1.2 w hw emp w (join_emp w)).1 hdiv).elim
  · exact ⟨B, x, u, he⟩

private theorem dispose_test (γ : (model N).env Γ) (x : N) (w : Heap N)
    (hw : w = Heap.single x (.num 0)) : Probe (dispose N) γ x w := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset w.dom
  have hj := Heap.join_single ha (.num 0)
  refine ⟨_, _, hj, single_ne a, fun _ _ => trivial, fun b => ?_⟩
  have t := drop_type (P := (cell N (Γ := Γ)).wk (A := .unit)) (fun δ => unique δ.1)
  exact exits t ⟨trivial, trivial⟩ ⟨w, _, (cell_at γ x w).mpr hw, trivial, hj⟩

private theorem drains (γ : (model N).env (loc :: Γ)) (w : Heap N) (hw : w ∈ (cell N).sat γ) :
    Drains ((RTm.slet (dispose N) (receiver N)).den γ) w := by
  rw [← RTm.den_ssubst]
  have d := substituted (N := N) (Γ := Γ)
  obtain ⟨_, _, _, hx⟩ := exits d trivial hw
  obtain ⟨B, x, u, he, _, hd⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant) (supp γ)
  have hu : u = emp := reached (sound d γ).triple hw he hd
  refine ⟨?_, B, x, hu ▸ he⟩
  rw [(cell_at γ.1 γ.2 w).mp hw]
  exact single_ne _

private theorem receiver_test (γ : (model N).env (loc :: Γ)) (w : Heap N)
    (hw : w ∈ (cell N).sat γ) : Probe (.slet (dispose N) (receiver N)) γ () w := by
  obtain ⟨_, B, y, hr⟩ := drains γ w hw
  intro D
  obtain ⟨B₁, x, u, B₂, y', v, hx, hy, hd, eq⟩ :=
    Machine.Exits.of_bind (Machine.withGhost_equivariant Std.equivariant)
      ((receiver N).supports_den γ) hr (D ∪ supp γ)
  have hb := hd.mono_left Finset.subset_union_left
  have h := reached (sound (receiver_type (Γ := Γ)) γ).triple hw hx (hb.mono_right Finset.subset_union_right)
  have hu := (cell_at γ x u).mp h
  refine ⟨B₁, x, u, hx, hb.mono_right Finset.subset_union_left, ⟨?_, B₂, y', ?_⟩, dispose_test γ x u hu⟩
  · rw [hu]
    exact single_ne _
  · rwa [outcome_empty eq] at hy

theorem reject_reg (γ : (model N).env (loc :: Γ)) :
    ¬ RegTest (emptyExit N) (.slet (dispose N) (receiver N (Γ := Γ))) (cell N) := by
  intro h
  have hw := (cell_at γ.1 γ.2 _).mpr rfl
  obtain ⟨x, u, he, hn⟩ := h γ _ hw (drains γ _ hw) (receiver_test γ _ hw)
  exact hn he

theorem reject_lab (γ : (model N).env Γ) (φ : Fx) :
    ¬ LabTest (emptyExit N) (.slet (dispose N) (entry N (Γ := Γ))) (.arr loc (cell N) φ) := by
  intro h
  obtain ⟨a⟩ := Infinite.nonempty N
  let δ : (model N).env (loc :: Γ) := (γ, a)
  let w := Heap.single a (.num 0)
  have hw := (cell_at γ a w).mpr rfl
  have eq : (dispose N).den δ = (dispose N).den γ := by
    rw [← dispose_wk (N := N) (Γ := Γ) (A := loc), RTm.den_wk]
  have d := drains δ w hw
  change Drains (Tree.bind ((receiver N).den δ) ((dispose N).den δ)) w at d
  rw [eq] at d
  have g : Probe (.slet (dispose N) (entry N)) γ a w := by
    intro D
    obtain ⟨B, x, u, hx, hd, drain, ht⟩ := receiver_test δ w hw D
    rw [eq] at drain
    rw [← dispose_wk (N := N) (Γ := Γ) (A := loc), probe_wk] at ht
    exact ⟨B, x, u, hx, hd, drain, ht⟩
  obtain ⟨x, u, he, hn⟩ := h γ a w hw d g
  exact hn he

end SSA.BasePreservation.Invariant.Proofs
