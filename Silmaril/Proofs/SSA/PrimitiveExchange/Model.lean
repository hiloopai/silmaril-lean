module

public import Silmaril.SSA.PrimitiveExchange.Defs

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg
open scoped Pointwise

theorem edge_swap {a b : Cmd} {x y : Bit} {w u v : Int}
    (h : edge a x w u) (j : edge b y u v) : ∃ t, edge b y w t ∧ edge a x t v := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp only [edge] at *
  all_goals first
    | exact ⟨u, h, j⟩
    | exact ⟨v, by omega, by omega⟩
    | exact ⟨w, by omega, by omega⟩
    | exact ⟨v + 1, by omega, by omega⟩
    | by_cases p : w ≤ 0
      · exact ⟨w, by omega, by omega⟩
      · exact ⟨w - 1, by omega, by omega⟩

theorem supp_state (w : State) : supp (𝔸 := ℕ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

theorem supp_bit (x : Bit) : supp (𝔸 := ℕ) x = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => by cases x <;> rfl)

theorem supp_unit (x : PUnit.{1}) : supp (𝔸 := ℕ) x = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

theorem w1 : NomSepAlg.W1 ℕ State := by
  intro h g w _
  simp only [supp_state, Finset.union_empty]

theorem w2 : NomSepAlg.W2 ℕ State :=
  fun _ _ _ _ _ j _ _ _ _ => j

theorem nonempty (k : Op) (w : State) : (steps k w).Nonempty := by
  cases k with
  | cmd c =>
    cases c with
    | tick => exact ⟨_, stop, w.balance, rfl, rfl⟩
    | «seal» => exact ⟨_, stop, max 1 w.balance, by unfold edge; omega, rfl⟩
  | ch => exact ⟨_, Or.inl rfl⟩
  | alloc => exact newSet_nonempty w
  | read | write | free => exact Set.singleton_nonempty _

theorem ordinary {k : Op} (hk : k ≠ .alloc) {w : State}
    {o : Res ℕ (TyDen base (sig.etrg k) × State)} (ho : o ∈ steps k w) :
    ∃ x v, o = Res.mk ∅ (x,v) ∧ supp (𝔸 := ℕ) x = ∅ ∧ (footprint k = Set.univ ∨ v = w) := by
  cases k with
  | cmd c =>
    obtain ⟨x, n, _, rfl⟩ := ho
    exact ⟨_, _, rfl, supp_bit _, Or.inl rfl⟩
  | ch =>
    rcases ho with rfl | rfl <;> exact ⟨_, _, rfl, supp_bit _, Or.inr rfl⟩
  | alloc => exact (hk rfl).elim
  | read | write | free => exact ⟨_, _, ho, supp_unit _, Or.inr rfl⟩

private theorem closed {k : Op} {w : State} {o : Res ℕ (TyDen base (sig.etrg k) × State)}
    (ho : o ∈ steps k w) : supp (𝔸 := ℕ) o = ∅ := by
  by_cases h : k = .alloc
  · subst k
    exact Finset.subset_empty.mp ((newSet_supp ho).trans (supp_state w).subset)
  obtain ⟨x, v, rfl, hx, _⟩ := ordinary h ho
  simp only [Res.supp_mk, supp_prod, hx, supp_state, Finset.union_empty, Finset.sdiff_empty]

theorem noInvent : machine.NoInvent := by
  rintro ⟨k, a⟩ w O he o ho
  have hh := Option.some.inj he
  subst O
  exact (closed ho).subset.trans (Finset.empty_subset _)

theorem equivariant : machine.Equivariant := by
  rintro π ⟨k,a⟩ w
  change some (steps k w) = some ((π • ·) '' steps k w)
  congr 1
  have fixed o (ho : o ∈ steps k w) : π • o = o :=
    smul_eq_of_fixes_supp fun _ hx => by rw [closed ho] at hx; simp at hx
  exact Set.ext fun o => ⟨fun h => ⟨o, h, fixed o h⟩, fun ⟨p, hp, eq⟩ => ((fixed p hp).symm.trans eq) ▸ hp⟩

theorem specs_valid (k : Op) : (specs.sp k).Valid (specs.fresh k) := by
  intro a b h hh g w j
  refine ⟨steps k w, rfl, (nonempty k w).ne_empty, ?_⟩
  intro o ho
  by_cases hk : k = .alloc
  · subst k
    obtain ⟨l, hl, _, e⟩ := newSet_rep ho (supp a ∪ supp b ∪ supp h ∪ supp g)
    refine ⟨{l}, l, h, w, e, Finset.disjoint_singleton_left.mpr hl, j, hh, ?_, ?_⟩
    · rw [supp_prod, supp_state, Finset.union_empty, supp_name]
      exact Finset.subset_union_right
    · intro _
      exact (supp_name l).subset
  obtain ⟨x, v, e, hx, hv⟩ := ordinary hk ho
  have part : ∃ h', Join h' g v ∧ h' ∈ footprint k := by
    rcases hv with ht | rfl
    · exact ⟨⟨v.balance - g.balance⟩, Int.sub_add_cancel _ _, ht ▸ Set.mem_univ _⟩
    · exact ⟨h, j, hh⟩
  obtain ⟨h', hj, hp⟩ := part
  refine ⟨∅, x, h', v, e, Finset.disjoint_empty_left _, hj, hp, ?_, fun hf => (hk hf).elim⟩
  rw [supp_prod, supp_state, Finset.union_empty, hx]
  exact Finset.empty_subset _

end SSA.PrimitiveExchange.Proofs
