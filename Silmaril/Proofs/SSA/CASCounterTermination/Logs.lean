module

public import Silmaril.Proofs.SSA.CASCounterTermination.ViewFree

/-! The SC♭ log retains every successful increment. Allocation is
nominal, so even noncanonical representatives need a freshness proof. -/

@[expose] public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type}

def trail : ℕ → Trail A
  | 0 => Trail.one (.num 0)
  | i + 1 => (trail i).push (.num (i + 1))

private theorem last (i : ℕ) : (trail (A := A) i).last = .num i := by cases i <;> rfl

variable [DecidableEq A] [Infinite A] {w u : Logs A} {B : Finset A} {l : A}

-- As in Krishnaswami's RAV.alloc_mem, a renaming of a private result
-- must fix every name of the input, which still occurs in the output.
private theorem flat_alloc :
    (flat A).ActStep ⟨.inr .allocAt, Val.num 0⟩ w B l u ↔
      B = {l} ∧ l ∉ supp w ∧ u = w.insert l ⟨trail 0⟩ := by
  constructor
  · rintro ⟨O, step, mem, sub, hd⟩
    change some (allocate (.num 0) w) = some O at step
    cases Option.some.inj step
    obtain ⟨a, ha, _, eq⟩ := mem
    let cell : Excl (Trail A) := ⟨trail 0⟩
    obtain ⟨π, e, fix⟩ := Res.mk_eq_mk.1 eq.symm
    change π • (a, w.insert a cell) = (l, u) at e
    have el : π a = l := congrArg Prod.fst e
    have eu : π • w.insert a cell = u := congrArg Prod.snd e
    have input : supp (𝔸 := A) w ⊆ supp (a, w.insert a cell) := by
      rw [supp_prod]
      exact (FMap.supp_subset_insert (fun h => ha (w.dom_subset_supp h)) cell).trans
        Finset.subset_union_right
    have hw : π • w = w := smul_eq_of_fixes_supp fun b hb =>
      (fix b (input hb)).1 (fun he => ha (Finset.mem_singleton.1 he ▸ hb))
    have ina : a ∈ supp (𝔸 := A) (a, w.insert a cell) := by
      rw [supp_prod, supp_name]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self a)
    have inB : l ∈ B := el ▸ ((fix a ina).2).1 (Finset.mem_singleton_self a)
    refine ⟨Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.2 inB),
      Finset.disjoint_left.mp hd inB, ?_⟩
    · intro b hb
      have hs : b ∈ supp (𝔸 := A) (l, u) := sub hb
      rw [← e, mem_supp_smul] at hs
      have ea := ((fix _ hs).2).2 (by rw [FinPerm.apply_inv_self]; exact hb)
      rw [Finset.mem_singleton, ← el, ← Finset.mem_singleton.1 ea, FinPerm.apply_inv_self]
    · rw [← eu, FMap.smul_insert, hw, el]
      rfl
  · rintro ⟨rfl, hl, rfl⟩
    refine ⟨_, rfl, ⟨l, hl, by simp [Val.supp_num], rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hl⟩
    erw [supp_prod, supp_name]
    exact Finset.subset_union_left

theorem flat_moves (w : Logs A) : Moves (flat A) w (fun l i => w.insert l ⟨trail i⟩) where
  alloc := flat_alloc
  cas := by
    intro l i x B b u act
    have loc : (w.insert l ⟨trail i⟩).val l = some ⟨trail i⟩ := FMap.val_insert_self ..
    obtain ⟨e, ⟨y, _, _, eq⟩ | ⟨matchVal, eq⟩⟩ := (flat_cas loc).1 act
    · exact ⟨e, .inl ⟨y, Prod.mk.inj eq⟩⟩
    · rw [last] at matchVal
      subst x
      rw [FMap.insert_insert] at eq
      exact ⟨e, .inr ⟨(Prod.mk.inj eq).1, rfl, (Prod.mk.inj eq).2⟩⟩
  hit l i := (flat_cas (FMap.val_insert_self ..)).2
    ⟨rfl, .inr ⟨last i, by rw [FMap.insert_insert]; rfl⟩⟩
  miss l := (flat_cas (FMap.val_insert_self ..)).2
    ⟨rfl, .inl ⟨.num 1, List.mem_cons_self, by simp, rfl⟩⟩

end SSA.CASCounterTermination.Proofs
