module

public import Silmaril.Logic.Lem.Datatype.Model.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs

variable {H : Header} {G : Group H}

section Search
variable {k : Nat} {S : Fin k → Type} (grow : Table S → Table S)

private def ready (p : Table S) := Finset.univ.filter fun i => (p i).isSome

@[simp] private theorem mem_ready (p : Table S) (i : Fin k) : i ∈ ready p ↔ (p i).isSome := by
  simp [ready]

theorem search_complete (keep : ∀ p i, (p i).isSome → (grow p i).isSome)
    (stable : ∀ p, (∀ i, (grow p i).isSome → (p i).isSome) → ∀ i, S i → (p i).isSome)
    (i : Fin k) (x : S i) : (search grow k i).isSome := by
  have persists (p : Table S) : ready p ⊆ ready (grow p) :=
    fun j h => (mem_ready _ _).mpr (keep p j ((mem_ready _ _).mp h))
  have next (n : Nat) : search grow (n+1) = grow (search grow n) := tabulate_eq _
  have growth (n : Nat) : i ∈ ready (search grow n) ∨ n ≤ (ready (search grow n)).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rw [next]
      let p := search grow n
      by_cases found : i ∈ ready p
      · exact .inl (persists p found)
      · have ne : ready p ≠ ready (grow p) := by
          intro e
          apply found
          exact (mem_ready _ _).mpr (stable p (fun j h =>
            (mem_ready _ _).mp (e.ge ((mem_ready _ _).mpr h))) i x)
        exact .inr (Nat.lt_of_le_of_lt (ih.resolve_left found)
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨persists p, ne⟩)))
  apply (mem_ready _ _).mp
  rcases growth k with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le (Finset.subset_univ (ready (search grow k))) (by simpa using h)]
    exact Finset.mem_univ _

end Search

theorem tryNodes_iff {S : H.Index → Type} (p : Table S) (i : H.Index)
    {A : (c : G.Tag i) → G.Slot i c → Type}
    (field : ∀ c j, Option (A c j)) (node : ∀ c, (∀ j, A c j) → S i) :
    (G.tryNodes p i field node).isSome ↔ (p i).isSome ∨ ∃ c, ∀ j, (field c j).isSome := by
  unfold tryNodes
  cases p i <;> simp [List.findSome?_isSome_iff, Option.isSome_dite]

variable {V : H.Atom → Type} (leaf : ∀ a, Option (V a)) (supply : ∀ a, V a → (leaf a).isSome)
include supply in
private theorem stable (p : Table (fun i => G.Tree V (.member i)))
    (fixed : ∀ i, (G.stepWith leaf p i).isSome → (p i).isSome)
    {a : Field H} (t : G.Tree V a) : (G.fillWith leaf p a).isSome := by
  induction t with
  | atom a x => simpa [fillWith] using supply a x
  | many => rfl
  | pair x y hx hy =>
    obtain ⟨_, ex⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨_, ey⟩ := Option.isSome_iff_exists.mp hy
    simp [fillWith, ex, ey]
  | node i c xs ih =>
    exact fixed i ((tryNodes_iff p i _ _).mpr (.inr ⟨c, ih⟩))

include supply in
theorem searchWith_complete (i : H.Index) (x : G.Tree V (.member i)) :
    (search (G.stepWith leaf) H.names.length i).isSome :=
  search_complete _ (fun p j h => (tryNodes_iff p j _ _).mpr (.inl h))
    (fun p fixed _ t => stable leaf supply p fixed t) i x

theorem complete (inh : ∀ i, Nonempty (G.Seed (.member i))) :
    ∀ i, (G.pool H.names.length i).isSome := fun i =>
  (inh i).elim (searchWith_complete (fun _ => some ()) (fun _ _ => rfl) i)

theorem check_seed : G.check?.isSome ↔ (∀ i j, H.head i = H.head j → i = j) ∧
    (∀ i, H.head i ∉ H.old) ∧ ∀ i, Nonempty (G.Seed (.member i)) := by
  constructor
  · intro h
    let ok := G.check?.get h
    exact ⟨ok.distinct, ok.fresh, fun i => ⟨ok.seed i⟩⟩
  · rintro ⟨d, f, s⟩
    simp only [check?, dite_eq_left d, dite_eq_left f, dite_eq_left (complete s), Option.isSome_some]

end Silmaril.Logic.Lem.Datatype.Group.Proofs
