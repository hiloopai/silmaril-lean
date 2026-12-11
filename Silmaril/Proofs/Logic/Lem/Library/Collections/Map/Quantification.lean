module

public import Silmaril.Logic.Lem.Library.Collections.Map.Quantification.Defs
public import Silmaril.Logic.Lem.Library.Collections.Map.Thms

public section
namespace Silmaril.Logic.Lem.Library.Collections.Map.Proofs

variable {K V : Type} (m : Table K V) (P : K → V → Prop)

theorem allPairs_iff : allPairs m P ↔ allEntries m P ∧ graph m = Set.univ := by
  constructor
  · exact fun h => ⟨fun p _ => (h p.1 p.2).1, Set.eq_univ_iff_forall.mpr fun p => (h p.1 p.2).2⟩
  · rintro ⟨h, g⟩ k v
    have mem : (k, v) ∈ graph m := g.symm ▸ Set.mem_univ _
    exact ⟨h _ mem, mem⟩

theorem graph_ne_univ [Nonempty K] [Nontrivial V] : graph m ≠ Set.univ := by
  rintro e
  obtain ⟨k⟩ := ‹Nonempty K›
  obtain ⟨v, w, hn⟩ := exists_pair_ne V
  exact hn (congrArg Prod.snd (graph_injOn m (show (k, v) ∈ graph m by simp [e])
    (show (k, w) ∈ graph m by simp [e]) rfl))

theorem graph_univ_iff [Nonempty K] [Nonempty V] :
    graph m = Set.univ ↔ domain m = Set.univ ∧ Subsingleton V := by
  constructor
  · intro e
    have every (k : K) (v : V) : m k = some v :=
      Set.eq_univ_iff_forall.mp e (k, v)
    obtain ⟨k⟩ := ‹Nonempty K›
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨Set.eq_univ_iff_forall.mpr fun x => by simp [domain, every x v],
      ⟨fun a b => Option.some.inj ((every k a).symm.trans (every k b))⟩⟩
  · rintro ⟨h, u⟩
    refine Set.eq_univ_iff_forall.mpr fun p => ?_
    have present : (m p.1).isSome := Set.eq_univ_iff_forall.mp h _
    obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp present
    exact eq.trans (congrArg some (u.elim _ _))

end Silmaril.Logic.Lem.Library.Collections.Map.Proofs
