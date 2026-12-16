module

public import Silmaril.Proofs.SSA.BasePreservation.LoopNaturality.Calls
public import Silmaril.Proofs.SSA.BasePreservation.LoopNaturality.Read
import Silmaril.Proofs.SSA.BasePreservation.Invariant.Probe
import Silmaril.Proofs.SSA.BasePreservation.Invariant.RoundTrip

/-! Apply the release loop to the owned address. Use totality and
nonblocking of the other spelling to exhibit a run to the empty heap. -/

public section
noncomputable section

namespace SSA.BasePreservation.LoopNaturality.Proofs

open Nom Ref SSA.Std BaseStructure Escape SepAlg
open Invariant (loc finish entry dispose emptyExit)
open Invariant renaming cell → owned
open Invariant.Proofs (Drains sound reached cell_at dispose_wk)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private abbrev start (t : RTm (model N) Γ finish (.lab (.arr loc))) :=
  RTm.app (t.wk (A := loc)) (.var .z)

private theorem start_tree (t : RTm (model N) Γ finish (.lab (.arr loc))) (γ : (model N).env Γ) (x : N) :
    (start t).den (γ, x) = t.den γ x := by
  simp only [RTm.den, Model.val, Model.var]
  rw [RTm.den_wk]

private theorem entry_wk : (entry N (Γ := Γ)).wk (A := loc) = entry N := by
  simp only [entry, Invariant.receiver, RTm.wk, RTm.ren, Tm.ren]
  congr 3
  all_goals apply Assn.ext
  · rintro ⟨⟨γ, x⟩, b⟩
    simp only [Assn.ren, Assn.map]
    ext w
    exact (cell_at _ x w).trans (cell_at γ x w).symm
  · rintro ⟨γ, x⟩
    simp only [Assn.ren, Assn.map]
    ext w
    exact (cell_at _ x w).trans (cell_at γ x w).symm

private theorem release_call :
    Proven (.reg .tot (emptyExit N) (start (direct ((entry N (Γ := Γ)).ssubst (dispose N)))) (owned N) Fx.detNb) := by
  change Proven (.reg _ _ (.app (direct ((entry N (Γ := Γ)).ssubst (dispose N)).wk) (.var .z)) _ _)
  rw [ssubst_wk, entry_wk, dispose_wk]
  refine .conseq (.app release_left (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, a⟩ w hw
  change w ∈ (owned N (Γ := loc :: Γ)).sat ((γ, a), (model N).val (.var .z) (γ, a))
  simp only [Model.val, Model.var]
  exact (cell_at _ a w).mpr ((cell_at γ a w).mp hw)

private theorem drains (γ : (model N).env (loc :: Γ)) (w : Heap N) (hw : w ∈ (owned N).sat γ) :
    Drains ((start (direct ((entry N).ssubst (dispose N)))).den γ) w := by
  have d := sound (release_call (N := N) (Γ := Γ)) γ
  have nb := (d.2 .nb trivial).1 w hw emp w (join_emp w)
  rcases nb.2.1 with div | ⟨_, _, _, _, hx, _⟩
  · exact ((d.1.2 w hw emp w (join_emp w)).1 div).elim
  obtain ⟨B, x, u, he, _, hd⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant) (supp γ)
  have hu : u = emp := reached d.triple hw he hd
  refine ⟨?_, B, x, hu ▸ he⟩
  rw [(cell_at γ.1 γ.2 w).mp hw]
  intro h
  have hm := mem_dom_single γ.2 (.num 0)
  rw [h] at hm
  exact Finset.notMem_empty _ hm

theorem release_thread (γ : (model N).env Γ) (left : Bool) :
    let r := RTm.app (direct ((entry N (Γ := Γ)).ssubst (dispose N))).wk (.var .z)
    let s := RTm.app (inside (dispose N) (entry N (Γ := Γ))).wk (.var .z)
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (emptyExit N) (Parallel.beside left r) (owned N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (emptyExit N) (Parallel.beside left s) (owned N) ε) := by
  intro r s
  let t := start (RTm.fix (dispose N) (FixBeta.Release.body N (Γ := Γ)))
  have eq (δ : (model N).env (loc :: Γ)) : r.den δ = s.den δ ∧ s.den δ = t.den δ := by
    obtain ⟨δ, x⟩ := δ
    change (start _).den (δ, x) = (start _).den (δ, x) ∧ (start _).den (δ, x) = (start _).den (δ, x)
    rw [start_tree, start_tree, start_tree, tree, inside_tree]
    exact ⟨rfl, rfl⟩
  obtain ⟨ht, _, _, bad⟩ := FixBeta.Release.thread γ left
  have b : s.Thr := fun δ => (eq δ).2.symm ▸ ht δ
  have a : r.Thr := fun δ => (eq δ).1.symm ▸ b δ
  have d : Proven (.reg .part (emptyExit N) r (owned N) Fx.none) :=
    .subEffectReg (.forgetReg release_call) (Fx.le_none _)
  refine ⟨a, b, (Parallel.beside_iff left a).mpr d, ?_⟩
  intro m ε h
  apply bad .part .none
  apply (Parallel.beside_iff left ht).mpr
  have q := toMode_reg (Parallel.project left h) (Mode.Below.part _)
  have dr (δ : (model N).env (loc :: Γ)) (w : Heap N) (hw : w ∈ (owned N).sat δ) : Drains (s.den δ) w :=
    (eq δ).1 ▸ drains δ w hw
  exact drop_call q dr

end SSA.BasePreservation.LoopNaturality.Proofs
