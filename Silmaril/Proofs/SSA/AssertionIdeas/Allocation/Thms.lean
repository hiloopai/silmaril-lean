module

public import Silmaril.SSA.AssertionIdeas.Allocation.Defs

/-! # Why fresh address choice breaks bare equational framing -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Allocation

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Allocation
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB _root_.SSA.SepAlg

variable {H X L V : Type} [DecidableEq L]

theorem choose_exact [_root_.SSA.SepAlg H] (P : Set H) : Exact P (Ghost.choose X) := by
  intro h _ g w j Q
  change (∀ z : X × H, z.2 = w → Q z) ↔ ∀ x a, a = h → ∀ v, Join a g v → Q (x, v)
  exact ⟨fun b x a e v hv => b (x, v) (join_func (e ▸ hv) j),
    fun b (x, a) e => (show a = w from e).symm ▸ b x h rfl w j⟩

/-- Krishnaswami's exact §4.4 equation, at the empty heap. -/
theorem temporary_eq_any (v : V) :
    Equation {Heap.empty} (Heap.temporary (L := L) v) (Ghost.choose L) (fun _ => {Heap.empty}) := by
  apply equation_iff_guard.mpr
  constructor
  · rintro _ rfl
    change Catastrophic.wp _ _
    rw [Heap.temporary_returns]
    exact fun _ m => m.2
  · apply guard_iff.mpr
    rintro _ rfl
    simp [Heap.temporary_returns, Ghost.choose, Heap.empty]

/-- Already the single cell at address 5 in the note suffices. -/
theorem temporary_ne_any (a : L) (v u : V) (Q : Post (Heap L V) L) :
    ¬ Equation (star {Heap.empty} {Heap.cell a u}) (Heap.temporary v) (Ghost.choose L) Q := by
  intro eq
  have he := eq.agrees ⟨_, _, rfl, rfl, join_comm (join_emp (Heap.cell a u))⟩
  rw [Heap.temporary_returns] at he
  have bad := congrArg (fun z : Catastrophic (L × Heap L V) => (a, Heap.cell a u) ∈ z.forget) he
  simp [Ghost.choose, Heap.cell, Heap.get_put] at bad

theorem straight (b : Bool) :
    Silmaril.SSA.AssertionCompleteness.fragment False (fun _ => True) (sample b) := by
  exact ⟨trivial, trivial, trivial⟩

theorem sample_run (b : Bool) (γ : data.spec.Env ctx) :
    data.spec.run (sample b) γ .unit =
      seq (Heap.temporary γ.2) (fun l => ret (if b then Nat.pred l else l)) := by
  rw [Heap.temporary, seq_assoc]
  simp only [seq_assoc, ret_seq]
  change seq (Heap.alloc (data.spec.interp.interpP (Γ := ctx) (.var .z) γ)) (fun l =>
    seq (Heap.free (data.spec.interp.interpP (Γ := .base () :: ctx) (.var .z) (γ, l))) fun u =>
      ret (data.spec.interp.interpP (Γ := .unit :: .base () :: ctx)
        (if b then .pop () (.var (.s .z)) else .var (.s .z)) ((γ, l), u))) = _
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, SSA.Interp.interpP, SSA.Interp.var] <;> rfl

private theorem sample_wp (b : Bool) (γ : data.spec.Env ctx) (h : data.State)
    (Q : Nat × data.State → Prop) :
    Catastrophic.wp Q (data.spec.run (sample b) γ .unit h) ↔
      ∀ l, h.get l = none → Q (if b then Nat.pred l else l, h) := by
  rw [sample_run, seq, Heap.temporary_returns, Catastrophic.wp_bind]
  simp only [ret, Catastrophic.wp_defined, Catastrophic.wp_pure, Set.mem_ofPred_eq]
  exact ⟨fun ht l hl => ht (l, h) ⟨hl, rfl⟩, fun ht (l, _) ⟨hl, rfl⟩ => ht l hl⟩

theorem original : Relative data.spec (sample false) (sample true) pre post := by
  intro γ x
  cases x
  have typed (b : Bool) : pre γ .unit ⊆ raw (data.spec.run (sample b) γ .unit) (post γ) := by
    rintro _ rfl
    exact (sample_wp ..).mpr fun _ _ => rfl
  refine ⟨typed false, typed true, ?_⟩
  rintro _ rfl
  apply wp_ext
  intro Q
  rw [sample_wp, sample_wp]
  exact ⟨fun ht l _ => ht (Nat.pred l) rfl, fun ht l _ => ht (l + 1) rfl⟩

/-- The same framed heap admits result 5 via the predecessor of 6. -/
theorem distinguishes (v : Nat) :
    data.spec.run (sample false) (.unit, v) .unit (Heap.cell 5 0) ≠
      data.spec.run (sample true) (.unit, v) .unit (Heap.cell 5 0) := by
  intro same
  let test : Nat × data.State → Prop := fun z => z.1 ≠ 5
  have ht : Catastrophic.wp test (data.spec.run (sample false) (.unit, v) .unit (Heap.cell 5 0)) := by
    apply (sample_wp ..).mpr
    intro l hl e
    change l = 5 at e
    subst l
    simp [Heap.cell, Heap.get_put] at hl
  rw [same, sample_wp] at ht
  exact ht 6 (by rfl) rfl

/-- This rules out every frame-sound schema set, even if its *framed*
extensionality rule is enabled. -/
theorem incomplete {G : data.spec.Schemas} (laws : data.spec.Models G) (ext : Bool) :
    ¬ data.spec.Proves G ext (sample false) (sample true) pre post := by
  intro pr
  have eq := Spec.proves_sound (HeapTheory.valid data) laws pr (.unit, 0) .unit
  exact distinguishes 0 (eq.2.2 Heap.empty rfl _ _ (join_comm (join_emp (Heap.cell 5 0))))

/-- Target B fails for the four heap rules with ordinary congruence.
Target D derives this very equation with the bare extensionality rule. -/
theorem separates_B_D :
    ¬ data.spec.Proves (HeapTheory.Law data) false (sample false) (sample true) pre post ∧
      Derives data.spec (HeapTheory.Law data) (sample false) (sample true) pre post := by
  exact ⟨incomplete (HeapTheory.models data) false, (heap_complete data).mpr original⟩

end Silmaril.Proofs.SSA.AssertionIdeas.Allocation
