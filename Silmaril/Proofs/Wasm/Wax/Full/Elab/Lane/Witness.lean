module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

/-! # Proofs: the order witness of `before_hole`

See `Silmaril.Wasm.Wax.Full.Elab.Lane.Thms` for the statements.

* `witnessEvents_eq`: the unfolding of `witnessEvents`, as `holeEvents_eq` for `holeEvents`.
* `witnessEvents_perm`: by well-founded recursion on `sizeOf`, as `holeEvents` itself. At a
  struct literal the grouping `filter (·.1) ++ filter (!·.1)` is a permutation
  (`List.filter_append_perm`); elsewhere the children's events are concatenated in order.
* `witnessEvents_holes`: the same recursion on the hole subsequence; the grouping keeps the
  holes in their order (`List.filter_filter`), so only emissions move.
* `countHoles_witness`: from `witnessEvents_perm`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Elab.Proofs.Witness

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem witnessEvents_eq (i : Instr Loc) :
    witnessEvents i = match i.desc with
      | .hole => [(true, i.info)]
      | .cast ⟨.hole, l, _⟩ (.ascribed _) => [(true, l)]
      | d =>
        let inner := (holeEvents.children d).flatMap witnessEvents
        holeEvents.prefix d ++
          (if isStructLit d then inner.filter (·.1) ++ inner.filter (!·.1) else inner) ++
          [(false, i.info)] := by
  rw [witnessEvents]
  split <;> simp_all [List.flatMap_subtype]

theorem flatMap_perm_of {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

theorem witnessEvents_perm (i : Instr Loc) : (witnessEvents i).Perm (holeEvents i) := by
  obtain ⟨d, info, hints⟩ := i
  have ih : ∀ c ∈ holeEvents.children d, (witnessEvents c).Perm (holeEvents c) := fun c hc => by
    have := holeEvents.children_sizeOf_lt hc
    exact witnessEvents_perm c
  have hc := flatMap_perm_of ih
  have hgen : (holeEvents.prefix d ++
      (if isStructLit d then ((holeEvents.children d).flatMap witnessEvents).filter (·.1) ++
          ((holeEvents.children d).flatMap witnessEvents).filter (!·.1)
        else (holeEvents.children d).flatMap witnessEvents) ++ [(false, info)]).Perm
      (holeEvents.prefix d ++ (holeEvents.children d).flatMap holeEvents ++ [(false, info)]) := by
    refine List.Perm.append (List.Perm.append (.refl _) ?_) (.refl _)
    split
    · exact (List.filter_append_perm _ _).trans hc
    · exact hc
  rw [witnessEvents_eq, holeEvents_eq]
  simp only [Instr.desc, Instr.info]
  split <;> simp_all
termination_by sizeOf i
decreasing_by simp only [Instr.mk.sizeOf_spec]; omega

/-- The witness has exactly the hole events of `holeEvents`: the same holes, counted alike. -/
theorem countHoles_witness (i : Instr Loc) :
    ((witnessEvents i).filter (·.1)).length = countHoles i := by
  unfold countHoles
  exact ((witnessEvents_perm i).filter _).length_eq

theorem filter_flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (p : β → Bool)
    (h : ∀ a ∈ l, (f a).filter p = (g a).filter p) :
    (l.flatMap f).filter p = (l.flatMap g).filter p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.filter_append]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

/-- The witness lists the holes in the same order as `holeEvents`: it only moves emissions. -/
theorem witnessEvents_holes (i : Instr Loc) :
    (witnessEvents i).filter (·.1) = (holeEvents i).filter (·.1) := by
  obtain ⟨d, info, hints⟩ := i
  have ih : ∀ c ∈ holeEvents.children d,
      (witnessEvents c).filter (·.1) = (holeEvents c).filter (·.1) := fun c hc => by
    have := holeEvents.children_sizeOf_lt hc
    exact witnessEvents_holes c
  have hc := filter_flatMap_congr (fun e : Bool × Loc => e.1) ih
  have hgen : (holeEvents.prefix d ++
      (if isStructLit d then ((holeEvents.children d).flatMap witnessEvents).filter (·.1) ++
          ((holeEvents.children d).flatMap witnessEvents).filter (!·.1)
        else (holeEvents.children d).flatMap witnessEvents) ++ [(false, info)]).filter (·.1) =
      (holeEvents.prefix d ++ (holeEvents.children d).flatMap holeEvents ++ [(false, info)]).filter (·.1) := by
    simp only [List.filter_append]
    congr 1; congr 1
    split
    · rw [List.filter_append, List.filter_filter, List.filter_filter]
      have hnil : ∀ l : List (Bool × Loc), l.filter (fun _ => false) = [] :=
        fun l => List.filter_eq_nil_iff.2 (by simp)
      simp only [Bool.and_self, Bool.and_not_self, hnil, List.append_nil]
      exact hc
    · exact hc
  rw [witnessEvents_eq, holeEvents_eq]
  simp only [Instr.desc, Instr.info]
  split <;> simp_all
termination_by sizeOf i
decreasing_by simp only [Instr.mk.sizeOf_spec]; omega

end Silmaril.Wasm.Wax.Full.Elab.Proofs.Witness
