module

public import Silmaril.Semantics.MaurerWP.Footprint.Defs
public import Silmaril.Semantics.MaurerWP.Thms
import Silmaril.Proofs.Semantics.MaurerWP.Footprint

/-! The least sufficient submodel of a fixed reference, and the least
sufficient set of whole instructions to enable. -/

public section

namespace Silmaril.Semantics.MaurerWP

universe u v j
variable {α : Type u} {σ : Type v} {ι : Type j}
variable {m n : Model α σ} {w : List α} {s t x : σ} {a : α}
variable {d : ι → Request α σ} {keep more : α → σ → Prop}

@[simp] theorem visits_nil (m : Model α σ) (s : σ) (a : α) (x : σ) :
    ¬ Visits m [] s a x := by simp [Visits]

theorem visits_cons (m : Model α σ) (b : α) (w : List α) (s : σ) (a : α) (x : σ) :
    Visits m (b :: w) s a x ↔
      (b = a ∧ s = x) ∨ ∃ y, m b s = some y ∧ Visits m w y a x :=
  Proofs.visits_cons m b w s a x

theorem mem_iff_visits (r : run m w s = some t) (a : α) :
    a ∈ w ↔ ∃ x, Visits m w s a x := Proofs.mem_iff_visits r a

theorem run_agree (h : ∀ a x, Visits m w s a x → n a x = m a x) :
    run n w s = run m w s := Proofs.run_agree h

/-- Successful submodels must implement each visited reference transition. -/
theorem visited_step (h : Submodel n m) (r : run n w s = some t)
    (v : Visits m w s a x) : ∃ y, n a x = some y ∧ m a x = some y :=
  Proofs.visited_step h r v

theorem restrict_step (m : Model α σ) (keep : α → σ → Prop) (a : α) (x y : σ) :
    restrict m keep a x = some y ↔ keep a x ∧ m a x = some y :=
  Proofs.restrict_step m keep a x y

theorem restrict_submodel (m : Model α σ) (keep : α → σ → Prop) :
    Submodel (restrict m keep) m := Proofs.restrict_submodel m keep

theorem restrict_mono (h : Submodel m n) (k : ∀ a x, keep a x → more a x) :
    Submodel (restrict m keep) (restrict n more) := by
  intro a x y step
  obtain ⟨ok, e⟩ := (restrict_step ..).mp step
  exact (restrict_step ..).mpr ⟨k a x ok, h a x y e⟩

theorem run_restrict (m : Model α σ) (keep : α → σ → Prop) (w : List α) (s t : σ) :
    run (restrict m keep) w s = some t ↔
      run m w s = some t ∧ ∀ a x, Visits m w s a x → keep a x :=
  Proofs.run_restrict m keep w s t

theorem wp_restrict (m : Model α σ) (keep : α → σ → Prop) (w : List α)
    (Q : σ → Prop) (s : σ) :
    wp (restrict m keep) w Q s ↔ wp m w Q s ∧ ∀ a x, Visits m w s a x → keep a x := by
  simp only [wp, run_restrict, and_right_comm, exists_and_right]

theorem Submodel.satisfies (h : Submodel m n) (sat : Satisfies m d) :
    Satisfies n d := fun i => h.wp (sat i)

theorem restrict_satisfies (m : Model α σ) (keep : α → σ → Prop)
    (d : ι → Request α σ) :
    Satisfies (restrict m keep) d ↔
      Satisfies m d ∧ ∀ a x, footprint m d a x → keep a x := by
  simp only [Satisfies, wp_restrict, forall_and, footprint]
  exact and_congr_right fun _ => ⟨fun h a x ⟨i, v⟩ => h i a x v, fun h i a x v => h a x ⟨i, v⟩⟩

theorem least_submodel (m : Model α σ) (d : ι → Request α σ) :
    Submodel (least m d) m := restrict_submodel m (footprint m d)

/-- The restricted model reproduces every requested run, including failure. -/
theorem least_run (m : Model α σ) (d : ι → Request α σ) (i : ι) :
    run (least m d) (d i).word (d i).start = run m (d i).word (d i).start :=
  run_agree (fun a x v => ite_eq_left (show footprint m d a x from ⟨i, v⟩))

theorem least_satisfies (sat : Satisfies m d) : Satisfies (least m d) d :=
  (restrict_satisfies ..).mpr ⟨sat, fun _ _ h => h⟩

theorem least_below (h : Submodel n m) (sat : Satisfies n d) :
    Submodel (least m d) n := Proofs.least_below h sat

/-- Below a feasible reference, the sufficient models form the entire interval
from `least m d` to `m`. Infeasibility rules out *all* submodels. -/
theorem satisfies_iff (h : Submodel n m) :
    Satisfies n d ↔ Satisfies m d ∧ Submodel (least m d) n :=
  ⟨fun sat => ⟨h.satisfies sat, least_below h sat⟩,
    fun ⟨sat, lower⟩ => lower.satisfies (least_satisfies sat)⟩

theorem least_sufficient (sat : Satisfies m d) :
    Submodel (least m d) m ∧ Satisfies (least m d) d ∧
      ∀ n, Submodel n m → Satisfies n d → Submodel (least m d) n :=
  ⟨least_submodel m d, least_satisfies sat, fun _ => least_below⟩

/-- Once all requests succeed, extending the reference leaves the least
model unchanged. Determinism fixes the paths already taken. -/
theorem least_eq_of_submodel (h : Submodel m n) (sat : Satisfies m d) :
    least m d = least n d := by
  have lower := least_below ((least_submodel m d).trans h) (least_satisfies sat)
  have upper := least_below (lower.trans (least_submodel m d)) (least_satisfies (h.satisfies sat))
  exact upper.antisymm lower

/-- No extra pairs are defined and no visited pair is missing. -/
theorem least_defined (sat : Satisfies m d) (a : α) (x : σ) :
    (∃ y, least m d a x = some y) ↔ footprint m d a x :=
  Proofs.least_defined sat a x

theorem mask_submodel (m : Model α σ) (enabled : α → Prop) :
    Submodel (mask m enabled) m := restrict_submodel m _

theorem mask_mono {enabled more : α → Prop} (h : Submodel m n)
    (k : ∀ a, enabled a → more a) : Submodel (mask m enabled) (mask n more) :=
  restrict_mono h (fun a _ => k a)

theorem run_mask (m : Model α σ) (enabled : α → Prop) (w : List α) (s t : σ) :
    run (mask m enabled) w s = some t ↔
      run m w s = some t ∧ ∀ a ∈ w, enabled a :=
  Proofs.run_mask m enabled w s t

theorem wp_mask (m : Model α σ) (enabled : α → Prop) (w : List α)
    (Q : σ → Prop) (s : σ) :
    wp (mask m enabled) w Q s ↔ wp m w Q s ∧ ∀ a ∈ w, enabled a := by
  simp only [wp, run_mask, and_right_comm, exists_and_right]

/-- Least enabling predicate, ordered by inclusion, among whole-instruction masks. -/
theorem mask_satisfies (m : Model α σ) (enabled : α → Prop) (d : ι → Request α σ) :
    Satisfies (mask m enabled) d ↔ Satisfies m d ∧ ∀ a, used d a → enabled a := by
  simp only [Satisfies, wp_mask, forall_and, used]
  exact and_congr_right fun _ => ⟨fun h a ⟨i, v⟩ => h i a v, fun h i a v => h a ⟨i, v⟩⟩

theorem least_mask (sat : Satisfies m d) :
    Satisfies (mask m (used d)) d ∧
      ∀ e, Satisfies (mask m e) d → Submodel (mask m (used d)) (mask m e) :=
  ⟨(mask_satisfies ..).mpr ⟨sat, fun _ h => h⟩,
    fun _ h => mask_mono (Submodel.refl m) ((mask_satisfies ..).mp h).2⟩

theorem least_below_mask (sat : Satisfies m d) :
    Submodel (least m d) (mask m (used d)) :=
  least_below (mask_submodel m (used d)) (least_mask sat).1

theorem mem_trace (m : Model α σ) (w : List α) (s : σ) (a : α) (x : σ) :
    (a, x) ∈ trace m w s ↔ Visits m w s a x :=
  Proofs.mem_trace m w s a x

theorem finiteLeast_eq [DecidableEq α] [DecidableEq σ]
    (m : Model α σ) (d : ι → Request α σ) (indices : List ι) (covers : ∀ i, i ∈ indices) :
    finiteLeast m d indices = least m d :=
  Proofs.finiteLeast_eq m d indices covers

end Silmaril.Semantics.MaurerWP
