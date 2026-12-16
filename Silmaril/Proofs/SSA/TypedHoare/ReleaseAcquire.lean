module

public import Silmaril.SSA.TypedHoare.ReleaseAcquire.Defs

public section

namespace Silmaril.SSA.TypedHoare.ReleaseAcquire.Proofs

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg SSA.RAModelBridge Silmaril.Logic.Hoare.Typed
open SeparationInstitution.ReleaseAcquire (Start Runs runs_iff)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Reserve immutable names not yet present by extending the frame. -/
private theorem extend (h : Heap A) (D : Finset A) :
    ∃ g w, Join h g w ∧ D ⊆ supp w := by
  induction D using Finset.induction with
  | empty => exact ⟨emp, h, join_emp h, Finset.empty_subset _⟩
  | @insert x D _ ih =>
    obtain ⟨g, w, j, hs⟩ := ih
    by_cases hx : x ∈ supp w
    · exact ⟨g, w, j, Finset.insert_subset hx hs⟩
    have a := Heap.join_single (h := w) (l := x) (fun h => hx (Heap.dom_subset_supp w h)) (.num 0)
    obtain ⟨g', _, j'⟩ := join_assoc j a
    refine ⟨g', _, j', ?_⟩
    rw [Heap.w1 _ _ _ a, Heap.supp_single]
    exact Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self ..))
      (hs.trans Finset.subset_union_left)

theorem entry_exists (root : A) (names : Finset A) (h : Heap A) :
    ∃ m : Start A, m.root = root ∧ m.admits names h := by
  obtain ⟨g, w, j, hs⟩ := extend h names
  exact ⟨⟨root, Memory.initial w, g⟩, rfl, hs.trans (Finset.subset_insert _ _),
    initial_wf w, j, initial_visible⟩

variable (F : Frontend (Concurrent.Region (Std.thr A))) {i : F.program.Input} {o : F.program.Output}
  {p : Set ((Std.model A).env (F.context i) × Heap A)} {r : F.program.Code i o}
  {q : (Std.model A).env (F.context i) → Set ((Std.model A).lab (F.exits o) × Heap A)}

theorem partial_iff :
    PartialCorrectness (logic F) p r q ↔
      ∀ γ, Runs .part (supp γ) ((F.lower r).den γ) (slice p γ) (q γ) := by
  exact ⟨fun h γ => runs_iff.mpr fun m w hw => h (γ, w) hw m,
    fun h ⟨γ, w⟩ hw m => runs_iff.mp (h γ) m w hw⟩

theorem total_iff :
    TotalCorrectness (logic F) p r q ↔
      ∀ γ, Runs .tot (supp γ) ((F.lower r).den γ) (slice p γ) (q γ) := by
  constructor
  · intro t γ
    refine runs_iff.mpr fun m h hp ha => ?_
    have b := t.2 (γ, h) hp m ha
    exact ⟨t.1 (γ, h) hp m ha, b.1, b.2.1, b.2.2⟩
  · intro t
    refine ⟨(partial_iff F).mpr (fun γ => (t γ).forget), fun ⟨γ, h⟩ hp m ha => ?_⟩
    have d := runs_iff.mp (t γ) m h hp ha
    exact ⟨d.finite, d.unblocked, d.completion⟩

variable {P : CAssn (Std.thr A) (F.context i)} {L : LTyR (Std.thr A).parts (F.context i) (F.exits o)}

theorem of_valid (v : CValidReg L (F.lower r) P) (hp : p ⊆ Concurrent.entry P) :
    PartialCorrectness (logic F) p r (Concurrent.exit L) := by
  refine (partial_iff F).mpr fun γ => runs_iff.mpr fun m h hh ha => ?_
  have tr := SeparationInstitution.ReleaseAcquire.region
    (SeparationInstitution.Concurrent.region_part.mpr v) γ (fun e => nomatch e)
  exact runs_iff.mp tr m h (hp hh) ha

theorem of_valid_total (v : CValidRegT L (F.lower r) P)
    (hp : p ⊆ Concurrent.entry P) (hd : Concurrent.Discharged L) :
    TotalCorrectness (logic F) p r (Concurrent.exit L) := by
  refine (total_iff F).mpr fun γ => runs_iff.mpr fun m h hh ha => ?_
  have tr := SeparationInstitution.ReleaseAcquire.region
    (SeparationInstitution.Concurrent.region_tot.mpr v) γ (fun _ => hd γ)
  exact runs_iff.mp tr m h (hp hh) ha

theorem sound (E : CEffAlg (Std.thr A)) (Ax : CAx (Std.thr A)) : Sound (proofs F E Ax) := by
  constructor
  · rintro i o p r q ⟨P, L, ε, hp, rfl, _, d⟩
    have v := CDerOn.valid_std Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.localAct
      Std.specs_valid (fun h => h.1 rfl) (fun h => h.2 rfl) d
    exact of_valid F v.1 hp
  · rintro i o p r q ⟨P, L, ε, hp, rfl, hd, d⟩
    have v := CDerOn.valid_std Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.localAct
      Std.specs_valid (fun h => h.1 rfl) (fun h => h.2 rfl) d
    exact of_valid_total F v.1 hp (hd rfl)

end Silmaril.SSA.TypedHoare.ReleaseAcquire.Proofs
