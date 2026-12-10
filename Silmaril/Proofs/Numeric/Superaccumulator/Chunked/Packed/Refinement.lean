module

public import Silmaril.Numeric.Superaccumulator.Chunked.Packed.Defs
public import Silmaril.Numeric.Superaccumulator.Chunked.Thms
public import Silmaril.Numeric.Superaccumulator.Thms

/-! Coupling the limb transitions to the grid fold and the shared metadata. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Chunked.Packed

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric.Superaccumulator Silmaril.Numeric.Superaccumulator.Chunked.Packed

variable {F : Interchange} {k : Kind} {w n : Nat} {α : Type}

private def attach (d : State F k) (s : Chunked.State w n) : Acc F k w n :=
  ⟨s, d.count, d.summary⟩

private theorem observe_attach (d : State F k) (s : Chunked.State w n)
    (h : Chunked.value s = d.total) : (attach d s).observe = d := by
  simp only [attach, Acc.observe, h]

private theorem attach_spec (d : State F k) (r : Option (Chunked.State w n))
    (h : r.map Chunked.value = if Chunked.Fits w n d.total then some d.total else none) :
    (r.map (attach d)).map Acc.observe = if Chunked.Fits w n d.total then some d else none := by
  split at h <;> rename_i hf
  · obtain ⟨s, rfl, hs⟩ := Option.map_eq_some_iff.mp h
    simp only [hf, ↓reduceIte, Option.map_some, observe_attach d s hs]
  · rw [Option.map_eq_none_iff] at h
    simp only [hf, ↓reduceIte, h, Option.map_none]

theorem push_spec (hw : 0 < w) (a : Acc F k w n) (d : State F k) :
    (a.push? d).map Acc.observe =
      if Chunked.Fits w n (a.observe.total + d.total) then some (a.observe.merge d) else none :=
  attach_spec (a.observe.merge d) _ (Chunked.insert_spec hw a.limbs d.total)

theorem merge_spec (hw : 0 < w) (a b : Acc F k w n) :
    (a.merge? b).map Acc.observe =
      if Chunked.Fits w n (a.observe.total + b.observe.total)
      then some (a.observe.merge b.observe) else none :=
  attach_spec (a.observe.merge b.observe) _ (Chunked.merge_spec hw a.limbs b.limbs)

private theorem fold_attach (f : α → State F k) (xs : List α) (d : State F k)
    (s : Chunked.State w n) :
    xs.foldlM (fun a x => a.push? (f x)) (attach d s) =
      ((xs.map (fun x => (f x).total)).foldlM Chunked.insert? s).map
        (attach (xs.foldl (fun a x => a.merge (f x)) d)) := by
  induction xs generalizing d s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.map_cons, List.foldlM_cons, List.foldl_cons]
    change (((Chunked.insert? s (f x).total).map (attach (d.merge (f x)))).bind _) = _
    cases Chunked.insert? s (f x).total with
    | none => rfl
    | some t => exact ih (d.merge (f x)) t

theorem grid_terms (f : α → State F k) (t : Plan α) :
    (t.grid f).terms = t.inputs.map (fun x => (f x).total) := by
  induction t <;> simp [Plan.grid, Plan.inputs, Chunked.Tree.terms, *]

/-- Proof-only separation of the single-pass execution into limbs and metadata. -/
private theorem run_attach (f : α → State F k) (t : Plan α) :
    t.run? w n f = ((t.grid f).reduce? w n).map (attach (reduce f t.inputs)) := by
  induction t with
  | block xs => exact fold_attach f xs {} (Chunked.zero w n)
  | join l r il ir =>
    simp only [Plan.run?, Plan.grid, Plan.inputs, Chunked.Tree.reduce?, il, ir, reduce_append]
    cases (l.grid f).reduce? w n <;> cases (r.grid f).reduce? w n <;> rfl

theorem run_spec (hw : 0 < w) (f : α → State F k) (t : Plan α) (d : State F k) :
    (t.run? w n f).map Acc.observe = some d ↔
      (t.grid f).Safe w n ∧ reduce f t.inputs = d := by
  rw [run_attach]
  have ht : (t.grid f).terms.sum = (reduce f t.inputs).total := by
    rw [grid_terms, reduce_total]
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp ha
    have hv := (Chunked.reduce_spec (n := n) hw (t.grid f) (Chunked.value s)).mp (by simp [hs])
    exact ⟨hv.1, (observe_attach _ s (hv.2.symm.trans ht)).symm⟩
  · rintro ⟨hs, rfl⟩
    have hv := (Chunked.reduce_spec hw (t.grid f) _).mpr ⟨hs, ht⟩
    obtain ⟨s, hr, h⟩ := Option.map_eq_some_iff.mp hv
    rw [hr, Option.map_some, Option.map_some, observe_attach _ s h]

theorem run_perm_of_safe (hw : 0 < w) (f : α → State F k) {a b : Plan α}
    (hp : a.inputs.Perm b.inputs) (ha : (a.grid f).Safe w n) (hb : (b.grid f).Safe w n) :
    a.run? w n f = b.run? w n f := by
  have hg : (a.grid f).terms.Perm (b.grid f).terms := by
    rw [grid_terms, grid_terms]
    exact hp.map _
  rw [run_attach, run_attach, Chunked.reduce_eq_of_safe hw ha hb hg, reduce_perm f hp]

theorem finish_spec (hw : 0 < w) (f : α → State F k) (mode : RoundingMode)
    (t : Plan α) (y : Result (Binary F)) :
    t.finish? w n f mode = some y ↔
      (t.grid f).Safe w n ∧ (reduce f t.inputs).finish mode = y := by
  unfold Plan.finish?
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have he := (run_spec (n := n) hw f t a.observe).mp (by simp [ha])
    exact ⟨he.1, by rw [he.2]; rfl⟩
  · rintro ⟨hs, rfl⟩
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp ((run_spec hw f t _).mpr ⟨hs, rfl⟩)
    simp only [ha, Option.map_some, Acc.finish, he]

theorem lowWords_sufficient (F : Interchange) (k : Kind) (hw : 0 < w) {m len : Nat}
    (hlen : len ≤ m) : width F k len ≤ w * (lowWords F k w m + 1) := by
  have hl := Nat.clog_mono_right 2 hlen
  have hd := Nat.mod_add_div (termBits F k + Nat.clog 2 m) w
  have hr := Nat.mod_lt (termBits F k + Nat.clog 2 m) hw
  simp only [lowWords, width, Nat.add_sub_cancel, Nat.mul_succ]
  omega

theorem width_pos_of_capacity {len : Nat} (hc : width F k len ≤ w * (n + 1)) : 0 < w := by
  cases w with
  | zero => simp [width] at hc
  | succ _ => omega

theorem grid_budget (f : α → State F k) (t : Plan α)
    (hf : ∀ x, |(f x).total| < (2 : ℤ) ^ termBits F k)
    (hc : width F k t.inputs.length ≤ w * (n + 1)) :
    (Chunked.weight (t.grid f).terms : Int) < Chunked.limit w n := by
  have hw := width_pos_of_capacity hc
  rw [grid_terms]
  apply Chunked.bit_budget (e := Nat.clog 2 t.inputs.length) (p := termBits F k)
  · rw [List.length_map]
    exact Nat.le_pow_clog (by decide) _
  · intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    have h : ((f x).total.natAbs : ℤ) < (2 : ℤ) ^ termBits F k := by simpa using hf x
    exact_mod_cast h
  · rw [width, Nat.mul_succ] at hc
    omega

theorem run_perm (f : α → State F k) {a b : Plan α} (hp : a.inputs.Perm b.inputs)
    (hf : ∀ x, |(f x).total| < (2 : ℤ) ^ termBits F k)
    (hc : width F k a.inputs.length ≤ w * (n + 1)) : a.run? w n f = b.run? w n f := by
  have ha := Chunked.safe_of_weight _ (grid_budget f a hf hc)
  rw [hp.length_eq] at hc
  have hb := Chunked.safe_of_weight _ (grid_budget f b hf hc)
  exact run_perm_of_safe (width_pos_of_capacity hc) f hp ha hb

end Silmaril.Proofs.Numeric.Superaccumulator.Chunked.Packed
