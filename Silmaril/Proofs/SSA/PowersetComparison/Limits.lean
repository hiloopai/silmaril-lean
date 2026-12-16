module

public import Silmaril.SSA.PowersetComparison.Limits.Defs

/-! A new test of C2 in Neel Krishnaswami's powerset note, §7.4. -/

public section

namespace Silmaril.SSA.PowersetComparison.Bit.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory Silmaril.Relational.UB

theorem supply_infinite (b : Bool) : (supply b).Infinite := by
  apply (Set.infinite_range_of_injective (f := fun x : ℕ => (x, b)) ?_).mono
  · rintro _ ⟨_, rfl⟩
    rfl
  · exact fun _ _ h => congrArg Prod.fst h

private noncomputable def sample (n : Bool) (a : Beh data.State Loc) : Beh data.State Bool :=
  seq a (fun l => seq (Heap.free l) fun _ => ret (color n l))

private theorem run (n : Bool) (γ : data.spec.Env ctx) :
    data.spec.run (code n) γ .unit = sample n (Heap.alloc γ.2) := by
  unfold code sample
  simp only [Spec.run, Spec.eval, Interp.interpL, Interp.interpP, Interp.var]
  rfl

private theorem restricted (n : Bool) (γ : data.spec.Env ctx) (B : Set Loc) :
    (point (reserve data B) ⟨code n, γ, .unit⟩).eval.1 = sample n (allocIn B γ.2) := by
  unfold code sample
  simp only [point, Spec.Point.eval, Spec.eval, Interp.interpL, Interp.interpP, Interp.var]
  rfl

private theorem wp_sample (B : Set Loc) (v n : Bool) (w : data.State)
    (Q : Bool × data.State → Prop) :
    Catastrophic.wp Q (sample n (allocIn B v) w) ↔
      ∀ l ∈ B, w.get l = none → Q (color n l, w) := by
  simp only [sample, seq, wp_allocIn, Catastrophic.wp_bind, ret, Heap.free, Heap.get_put,
    Catastrophic.wp_pure, Heap.put_put]
  constructor
  · intro h l b e
    simpa only [← e, Heap.put_get] using h l b e
  · intro h l b e
    rw [← e, Heap.put_get]
    exact h l b e

private theorem unrestricted (v : Bool) :
    Heap.alloc (L := Loc) v = allocIn Set.univ v := by
  funext w
  apply wp_ext
  intro Q
  simp only [wp_allocIn, Heap.wp_alloc, Set.mem_univ, true_implies]

/-- Every frame still leaves at least one vacant location of each class.
Either program restores the whole heap and can return either bit. -/
theorem outcomes (n : Bool) (γ : data.spec.Env ctx) (w : data.State) :
    data.spec.run (code n) γ .unit w = Catastrophic.defined {p | p.2 = w} := by
  rw [run, unrestricted]
  apply wp_ext
  intro Q
  rw [wp_sample]
  constructor
  · rintro h ⟨b, u⟩ e
    change u = w at e
    subst u
    obtain ⟨l, k, j⟩ := vacant _ (supply_infinite (if n then !b else b)) w
    have eq : color n l = b := by
      change l.2 = _ at k
      cases n <;> simp [color, k]
    rw [← eq]
    exact h l trivial j
  · exact fun h l _ _ => h _ rfl

private theorem correct (n : Bool) : data.spec.Correct (code n) pre post := by
  rintro γ ⟨⟩ p hp g w j
  rw [outcomes]
  rintro ⟨b, u⟩ e
  change u = w at e
  subst u
  exact ⟨p, hp, j⟩

/-- Negative answer to C2 with the six schemas, all valid entailments
and even arbitrary intermediate loops. Extensionality proves this pair. -/
theorem counterexample :
    data.spec.Equivalent (code false) (code true) pre post ∧
    data.spec.Proves (Law data) true (code false) (code true) pre post ∧
    ¬ data.spec.Proves (Law data) false (code false) (code true) pre post := by
  have h : data.spec.Equivalent (code false) (code true) pre post := by
    rintro γ ⟨⟩
    exact ⟨correct false γ .unit, correct true γ .unit,
      fun _ _ _ w _ => (outcomes false γ w).trans (outcomes true γ w).symm⟩
  refine ⟨h, (complete_with_heap_rules data).mpr h, fun d => ?_⟩
  let γ : data.spec.Env ctx := (.unit, false)
  let w : data.State := Heap.empty
  have e := (every_supply data _ (supply_infinite false) (d γ .unit)).2.2 w rfl emp w (join_emp w)
  rw [restricted, restricted] at e
  let Q : Bool × data.State → Prop := fun p => p.1 = false
  have k : Catastrophic.wp Q (sample false (allocIn (supply false) false) w) :=
    (wp_sample ..).mpr fun _ h _ => h
  change sample false (allocIn _ false) w = sample true (allocIn _ false) w at e
  rw [e] at k
  exact Bool.noConfusion ((wp_sample ..).mp k (0, false) rfl rfl)

end Silmaril.SSA.PowersetComparison.Bit.Proofs
