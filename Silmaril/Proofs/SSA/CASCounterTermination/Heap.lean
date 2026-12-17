module

public import Silmaril.Proofs.SSA.CASCounterTermination.ViewFree
import Silmaril.Proofs.SSA.CASCounterTermination.Counter
import Silmaril.SSA.MixedSCBounds.Pool.Thms

public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A]
    {l : A} {h g : Heap A} {B : Finset A} {x y v : Val A} {b : Val A ⊕ PUnit.{1}}

theorem strong_total (h : Heap A) :
    ¬ (strong A).PoolFaults (St.init (program A)) h ∧
    ¬ (strong A).PoolDeadlocks (St.init (program A)) h ∧
    ¬ (strong A).PoolDiverges (St.init (program A)) h := by
  obtain ⟨safe, live, term⟩ := total (ofHeap h) RA.View.zero
  rw [← erase_ofHeap h]
  exact ⟨strong_below.not_faults strong_equivariant safe,
    fun d => live (strong_below.deadlocks strong_equivariant strong_not_blocked safe d),
    fun d => term (strong_below.diverges strong_equivariant safe d)⟩

omit [Infinite A] in
private theorem overwrite (h : Heap A) (l : A) (v u : Val A) : (h.set l v).set l u = h.set l u :=
  Heap.ext_val (funext fun a => by by_cases e : a = l <;> simp [Heap.set_val, e])

theorem strong_moves (h : Heap A) : Moves (strong A) h (fun l i => h.set l (.num i)) where
  alloc := by
    intro B l u
    constructor
    · rintro ⟨_, step, mem, sub, hd⟩
      obtain ⟨e, hl, _, rfl⟩ := Std.alloc_memD16 step mem sub (by simp [Val.supp_num]) hd
      exact ⟨e, hl, rfl⟩
    · rintro ⟨rfl, hl, rfl⟩
      refine ⟨_, rfl, ⟨l, hl, by simp [Val.supp_num], rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hl⟩
      erw [supp_prod, supp_name]
      exact Finset.subset_union_left
  cas := by
    intro l i x B b u hs
    obtain ⟨e, eq⟩ := cas_iff.1 hs
    refine ⟨e, ?_⟩
    by_cases same : Val.num i = x
    · subst x
      simp [compareSwap, Heap.set_val, Atomic.vsucc, overwrite] at eq
      exact .inr ⟨eq.1.symm, rfl, eq.2.symm⟩
    · simp [compareSwap, Heap.set_val, same] at eq
      exact .inl ⟨_, eq.1.symm, eq.2.symm⟩
  hit l i := cas_iff.2 ⟨rfl, by simp [compareSwap, Heap.set_val, overwrite]⟩
  miss l := cas_iff.2 ⟨rfl, by simp [compareSwap, Heap.set_val]⟩

theorem weak_cas (e : h.val l = some v) :
    (weak A).ActStep ⟨.inr .cas, (l, x, y)⟩ h B b g ↔
      (strong A).ActStep ⟨.inr .cas, (l, x, y)⟩ h B b g ∨ (B = ∅ ∧ b = .inl v ∧ g = h) := by
  let replies : Set ((Val A ⊕ PUnit.{1}) × Heap A) :=
    {p | p = (.inl v, h) ∨ compareSwap l x y h = some p}
  have step : (weak A).step ⟨.inr .cas, (l, x, y)⟩ h = some (Res.mk ∅ '' replies) := by
    simp only [weak, weakStep, e, Option.map_some]
    rfl
  constructor
  · rintro ⟨O, eq, mem, sub, _⟩
    cases Option.some.inj (eq.symm.trans step)
    obtain ⟨p, hp, ep⟩ := mem
    obtain ⟨rfl, hd⟩ := Res.eq_of_mk_eq_mk_empty ep.symm
    have empty := disjoint_self.mp (hd.mono_right sub)
    rcases hp with hp | hp
    · exact .inr ⟨empty, Prod.mk.inj hp⟩
    · exact .inl (cas_iff.2 ⟨empty, hp⟩)
  · intro legal
    have ok : B = ∅ ∧ (b, g) ∈ replies := by
      rcases legal with hs | ⟨rfl, rfl, rfl⟩
      · obtain ⟨he, hv⟩ := cas_iff.1 hs
        exact ⟨he, .inr hv⟩
      · exact ⟨rfl, .inl rfl⟩
    obtain ⟨rfl, mem⟩ := ok
    exact ⟨_, step, ⟨_, mem, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem weak_moves (h : Heap A) : Moves (weak A) h (fun l i => h.set l (.num i)) := by
  have good := strong_moves h
  have loc (l : A) (i : ℕ) : (h.set l (.num i)).val l = some (.num i) := by simp [Heap.set_val]
  refine ⟨good.alloc, ?_, ?_, ?_⟩
  · intro l i x B b u act
    rcases (weak_cas (loc l i)).1 act with hs | ⟨e, hb, hu⟩
    · exact good.cas hs
    · exact ⟨e, .inl ⟨_, hb, hu⟩⟩
  · exact fun l i => (weak_cas (loc l i)).2 (.inl (good.hit l i))
  · exact fun l => (weak_cas (loc l 1)).2 (.inl (good.miss l))

end SSA.CASCounterTermination.Proofs
