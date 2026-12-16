module

public import Silmaril.SSA.RestrictiveExits.Total.Defs

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg _root_.SSA.Conservativity.Uniformity

open Witness (sig Action)
private abbrev Bit := PUnit.{1} ⊕ PUnit.{1}

private theorem support_state (x : State) : supp (𝔸 := ℕ) x = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) (fun _ _ => rfl))

private theorem support_free (x : Bit) (y : State) : supp (𝔸 := ℕ) (x,y) = ∅ := by
  rw [supp_prod, Std.supp_choice, support_state, Finset.union_empty]

private theorem read_mem {w u : State} {b : Bit} {B : Finset ℕ} {O : Set (Res ℕ (Bit × State))}
    (h : model.mach.step ⟨.read, ()⟩ w = some O) (hp : Res.mk B (b,u) ∈ O)
    (hb : B ⊆ supp (b,u)) : B = ∅ ∧ b = Sum.inr () ∧ u = w := by
  obtain rfl := Option.some.inj h
  rw [support_free] at hb
  obtain rfl := Finset.subset_empty.mp hb
  obtain ⟨π, he, _⟩ := Res.exists_perm_of_mk_eq (Set.mem_singleton_iff.mp hp) ∅ (by simp) (by simp)
  have fix : π • (b, u) = (b, u) := by cases b <;> rfl
  have he := fix.symm.trans he
  exact ⟨rfl, Prod.mk.inj he⟩

private theorem read_local : model.mach.LocalAct ⟨.read, ()⟩ where
  safe := fun _ _ => Option.some_ne_none _
  frame := fun {h g w} _ _ _ _ _ hj hstep hmem hsub _ _ => by
    obtain ⟨_, _, rfl⟩ := read_mem hstep hmem hsub
    exact ⟨h, hj⟩
  move := fun {h g w} _ _ _ _ h' g₂ w₂ _ hj hstep hmem hsub _ _ hj' hj₂ _ => by
    obtain ⟨rfl, rfl, rfl⟩ := read_mem hstep hmem hsub
    obtain rfl := join_cancel hj hj'
    exact ⟨w₂, _, hj₂, rfl, Set.mem_singleton _⟩

theorem machine :
    model.mach.Equivariant ∧ model.mach.NoInvent ∧
    (∀ a, model.mach.LocalAct a) ∧ NomSepAlg.W1 ℕ State ∧ NomSepAlg.W2 ℕ State := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro π ⟨f, v⟩ w
    cases f
    · show some _ = some _
      congr 1
      ext z
      constructor
      · rintro rfl
        exact ⟨_, rfl, rfl⟩
      · rintro ⟨_, rfl, rfl⟩
        rfl
    · show some _ = some _
      congr 1
      ext z
      constructor
      · rintro (rfl|rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, rfl⟩
      · rintro ⟨_, rfl|rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
  · rintro ⟨f, v⟩ w O h z hz
    have hs (b : Bit) (D : Finset ℕ) : supp (𝔸 := ℕ) (Res.mk (𝔸 := ℕ) ∅ (b,w)) ⊆ D := by
      rw [Res.supp_mk, Finset.sdiff_empty, support_free]; exact Finset.empty_subset _
    cases f <;> obtain rfl := Option.some.inj h
    · obtain rfl := hz; exact hs _ _
    · rcases hz with rfl|rfl <;> exact hs _ _
  · rintro ⟨f, v⟩
    cases f
    · exact read_local
    · exact model.sched.localAct
  · intro a b c _
    simp only [support_state, Finset.union_empty]
  · intro p w π _ _ hp _ _ _ _
    exact hp

theorem valid (f : Action) : (specs.sp f).Valid (specs.fresh f) := by
  intro a g u hu d w hj
  cases f
  · refine ⟨_, rfl, Set.singleton_ne_empty _, ?_⟩
    rintro z rfl
    refine ⟨∅, _, u, w, rfl, Finset.disjoint_empty_left _, hj, trivial, ?_, False.elim⟩
    rw [support_free]; exact Finset.empty_subset _
  · refine ⟨_, rfl, Set.nonempty_iff_ne_empty.mp ⟨_, Or.inl rfl⟩, ?_⟩
    rintro z (rfl|rfl) <;>
      refine ⟨∅, _, u, w, rfl, Finset.disjoint_empty_left _, hj, hu, ?_, False.elim⟩ <;>
      rw [support_free] <;> exact Finset.empty_subset _

theorem read_only : model.ReadOnly .read := fun _ _ _ h => ⟨.inr (), (Option.some.inj h).symm⟩

theorem read_det : model.Deterministic .read := by
  intro a w O h x hx y hy
  obtain rfl := Option.some.inj h
  exact hx.trans hy.symm

end Silmaril.SSA.RestrictiveExits.Total.Proofs
