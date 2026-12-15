module

public import Silmaril.SSA.SSANesting.Examples.Defs

/-! Typed examples on Neel Krishnaswami's ordinary SSA syntax. -/

public section

namespace SSA.Ord.NestingExamples.Proofs

open Flow

/-- Local typing, exact jumps and (N) permit a self-use. The program has only main. -/
theorem freshness_needed :
    selfUseProg.Exact ∧ (∀ b, selfUse.flow.Reach (some b)) ∧ selfUse.flow.Nesting ∧
      ¬ selfUse.flow.UseFresh ∧ ¬ ∃ D, selfUse.Derives (fun _ => True) D := by
  have hr : ∀ b, selfUse.flow.Reach (some b) := fun b => nomatch b.2
  have own : ∀ n, selfUse.flow.use n ⊆ selfUse.flow.bound n := fun _ _ hx => .inl hx
  have he : selfUse.flow.live none ⊆ selfUse.flow.inp := by
    apply live_least (V := fun _ => selfUse.flow.inp) _ none
    rintro n x ⟨hu | ⟨_, _, hx⟩, hk⟩
    · exact (hk (own n hu)).elim
    · exact hx
  have bad : ¬ selfUse.flow.UseFresh := by
    intro h
    have hx : ⟨.unit, .bnd none .z⟩ ∈ selfUse.flow.use none := ⟨.z, rfl⟩
    exact h _ _ hx (own _ hx)
  refine ⟨?_, hr, (nesting_iff hr).mpr ⟨he, selfUse.flow_consistent⟩, bad,
    fun h => bad ((Iface.derives_all_iff_live hr).mp h).1⟩
  rintro (_ | b) A i
  · cases i with
    | z => exact ⟨rfl, rfl⟩
    | s x => cases x
  · exact nomatch b.2

theorem selfUse_rejected : selfUse.checkNesting = false := by
  decide +kernel

end SSA.Ord.NestingExamples.Proofs

namespace SSA.Ord.Example.Proofs

open Flow

private theorem cases_block (b : iface.KLab all) :
    b = ⟨loop, trivial⟩ ∨ b = ⟨body, trivial⟩ := by
  rcases b with ⟨⟨_, x⟩, _⟩
  match x with
  | .z => exact .inl rfl
  | .s .z => exact .inr rfl

private theorem edge_loop : (iface.flowOn all).edge none ⟨loop, trivial⟩ := ⟨.z, rfl⟩

theorem all_reachable (b : iface.KLab all) : (iface.flowOn all).Reach (some b) := by
  rcases cases_block b with rfl | rfl
  · exact reach_main.edge edge_loop
  · exact (reach_main.edge edge_loop).edge ⟨.z, rfl⟩

/-- On the program of §3.4 every derivation has the displayed parent function. -/
theorem unique_tree {D : iface.KLab all → Option (iface.KLab all)}
    (hd : iface.Derives all D) : D = par := by
  have hl := ((Iface.derives_iff.mp hd).edge edge_loop).eq_main
  have hb : D ⟨body, trivial⟩ = some ⟨loop, trivial⟩ := by
    cases eq : D ⟨body, trivial⟩ with
    | none =>
      have he : D = flat := by
        funext b
        rcases cases_block b with rfl | rfl
        · exact hl
        · exact eq
      exact (not_derives_flat (he ▸ hd)).elim
    | some b =>
      rcases cases_block b with rfl | rfl
      · rfl
      · exact (hd.1.sanc_ne (sanc_par (par := D) _) eq).elim
  funext b
  rcases cases_block b with rfl | rfl
  · exact hl
  · exact hb

/-- (N4) The nesting and dominator trees coincide in §3.4. -/
theorem coincident_trees : (iface.flowOn all).nestingTree = par ∧
    ∀ b, (iface.flowOn all).IsIdom (par b) b := by
  obtain ⟨hf, hn⟩ := Iface.nesting_of_derives derives
  obtain ⟨hd, T, ht, hm⟩ := Iface.canonical_typed_derivations hf hn all_reachable
  exact ⟨unique_tree hd, unique_tree ht ▸ hm⟩

/-- Run the typed checker and both parent searches on the cyclic program. -/
theorem computed_tree :
    iface.checkNesting = true ∧ iface.findNestParent loop = some none ∧
      iface.findNestParent body = some (some loop) := by
  exact ⟨by decide +kernel, rfl, rfl⟩

end SSA.Ord.Example.Proofs
