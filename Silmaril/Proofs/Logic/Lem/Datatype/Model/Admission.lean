module

public import Silmaril.Logic.Lem.Datatype.Model.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs

variable {H : Header} {G : Group H}

private theorem tabulate_eq {n : Nat} {A : Fin n → Type} (f : ∀ i, A i) :
    tabulate f = f := by
  induction n with
  | zero => rfl
  | succ _ ih => exact funext (Fin.cases rfl (congrFun (ih fun i => f i.succ)))

private def ready (p : G.Pool) := Finset.univ.filter fun i => (p i).isSome

@[simp] private theorem mem_ready (p : G.Pool) (i : H.Index) : i ∈ ready p ↔ (p i).isSome := by
  simp [ready]

private theorem persists (p : G.Pool) : ready p ⊆ ready (G.step p) := by
  intro i h
  rw [mem_ready] at h ⊢
  cases e : p i <;> simp_all [step]

private theorem builds (p : G.Pool) (i : H.Index) (c : G.Tag i)
    (args : ∀ j, (G.fill p (G.field i c j)).isSome) : (G.step p i).isSome := by
  unfold step
  cases p i with
  | some _ => rfl
  | none =>
    apply List.findSome?_isSome_iff.mpr
    exact ⟨c, List.mem_finRange c, by simp [args]⟩

/-- If a round adds no type, structural induction excludes all missing types. -/
private theorem stable (p : G.Pool) (fixed : ready (G.step p) ⊆ ready p)
    {a : Field H} (t : G.Seed a) : (G.fill p a).isSome := by
  induction t with
  | atom | many => rfl
  | pair x y hx hy =>
    obtain ⟨_, ex⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨_, ey⟩ := Option.isSome_iff_exists.mp hy
    simp [fill, ex, ey]
  | node i c xs ih =>
    exact (mem_ready p i).mp (fixed ((mem_ready _ i).mpr (builds p i c ih)))

theorem complete (inh : ∀ i, Nonempty (G.Seed (.member i))) :
    ∀ i, (G.pool H.names.length i).isSome := by
  have growth (n : Nat) : ready (G.pool n) = Finset.univ ∨ n ≤ (ready (G.pool n)).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rw [pool, tabulate_eq]
      let p := G.pool n
      by_cases full : ready p = Finset.univ
      · exact .inl (Finset.Subset.antisymm (Finset.subset_univ _) (full ▸ persists p))
      · have ne : ready p ≠ ready (G.step p) := by
          intro e
          apply full
          apply Finset.eq_univ_of_forall
          intro i
          obtain ⟨t⟩ := inh i
          exact (mem_ready p i).mpr (stable p e.ge t)
        exact .inr (Nat.lt_of_le_of_lt (ih.resolve_left full)
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨persists p, ne⟩)))
  have full : ready (G.pool H.names.length) = Finset.univ := by
    rcases growth H.names.length with h | h
    · exact h
    · exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
  exact fun i => (mem_ready _ i).mp (full.symm ▸ Finset.mem_univ i)

theorem check_seed : G.check?.isSome ↔ (∀ i j, H.head i = H.head j → i = j) ∧
    (∀ i, H.head i ∉ H.old) ∧ ∀ i, Nonempty (G.Seed (.member i)) := by
  constructor
  · intro h
    let ok := G.check?.get h
    exact ⟨ok.distinct, ok.fresh, fun i => ⟨ok.seed i⟩⟩
  · rintro ⟨d, f, s⟩
    simp only [check?, dite_eq_left d, dite_eq_left f, dite_eq_left (complete s), Option.isSome_some]

end Silmaril.Logic.Lem.Datatype.Group.Proofs
