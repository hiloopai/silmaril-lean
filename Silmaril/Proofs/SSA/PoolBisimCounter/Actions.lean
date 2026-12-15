module

public import Silmaril.SSA.PoolBisimCounter.Defs
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms

/-! New proofs of the machine hypotheses in Neel Krishnaswami's concurrent model. -/

public section

namespace Silmaril.Proofs.SSA.PoolBisimCounter

open _root_.SSA Nom SepAlg Silmaril.SSA.PoolBisimCounter
open scoped ProdAlg

theorem supp_state (w : ℕ) : supp (𝔸 := ℤ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem supp_pair (b : Unit) (w : ℕ) : supp (𝔸 := ℤ) (b, w) = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem w1 : NomSepAlg.W1 ℤ ℕ := by
  intro h g w _
  simp only [supp_state, Finset.empty_union]

theorem w2 : NomSepAlg.W2 ℤ ℕ :=
  fun p w _ _ _ _ _ _ _ _ => ⟨w + p, rfl⟩

private theorem supp_outcome (o : Res ℤ (Unit × ℕ)) : supp (𝔸 := ℤ) o = ∅ := by
  refine Res.ind (motive := fun x => supp (𝔸 := ℤ) x = ∅) ?_ o
  rintro B ⟨b, w⟩
  rw [Res.supp_mk, supp_pair, Finset.empty_sdiff]

theorem equivariant (mode : Halt) : (machine mode).Equivariant := by
  intro π a w
  have fixed (o : Res ℤ (Unit × ℕ)) : π • o = o :=
    supp_supports o π (by simp [supp_outcome])
  change (machine mode).step a w = ((machine mode).step a w).map _
  cases (machine mode).step a w with
  | none => rfl
  | some O =>
    change some O = some ((fun o : Res ℤ (Unit × ℕ) => π • o) '' O)
    simp only [fixed, Set.image_id']

theorem noInvent (mode : Halt) : (machine mode).NoInvent := by
  intro a w O _ o _
  rw [supp_outcome]
  exact Finset.empty_subset _

theorem noBlock (a : sig.Act) (w : ℕ) : (machine .fault).step a w ≠ some ∅ := by
  rcases a with ⟨_ | _ | _, _⟩
  · simp [machine]
  · simp [machine]
  · by_cases h : w = 0 <;> simp [machine, h]

private theorem result_eq {B : Finset ℤ} {b : Unit} {v w : ℕ}
    (h : Res.mk B (b, v) = result w) : v = w := by
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp h
  exact congrArg Prod.snd he

/-- Once safe on a part, an action either blocks in every frame or changes
that part to the same new value in every frame. -/
private theorem extensions (mode : Halt) (a : sig.Act) (h : ℕ)
    (hs : (machine mode).step a h ≠ none) :
    (∀ g, (machine mode).step a (h + g) = some ∅) ∨
    ∃ h', ∀ g, (machine mode).step a (h + g) = some {result (h' + g)} := by
  rcases a with ⟨_ | _ | _, _⟩
  · right
    refine ⟨h + 1, fun g => ?_⟩
    rw [Nat.add_right_comm h 1 g]
    rfl
  · cases mode with
    | block => exact .inl (fun _ => rfl)
    | fault => exact (hs rfl).elim
  · have hh : h ≠ 0 := fun e => hs (by simp [machine, e])
    exact .inr ⟨h, fun g => ite_eq_right (by omega)⟩

theorem localAct (mode : Halt) (a : sig.Act) : (machine mode).LocalAct a where
  safe := by
    intro h g w hs hj
    change h + g = w at hj
    subst w
    rcases extensions mode a h hs with hb | ⟨h', hok⟩
    · rw [hb]; exact Option.some_ne_none _
    · rw [hok]; exact Option.some_ne_none _
  frame := by
    intro h g w O B b w' hs hj he hm _ _ _
    change h + g = w at hj
    subst w
    rcases extensions mode a h hs with hb | ⟨h', hok⟩
    · rw [hb, Option.some.injEq] at he
      subst O
      exact hm.elim
    · rw [hok, Option.some.injEq] at he
      subst O
      exact ⟨h', (result_eq hm).symm⟩
  move := by
    intro h g w O B b w' h' g₂ w₂ hs hj he hm hB _ _ hj' hj₂ _
    change h + g = w at hj
    change h + g₂ = w₂ at hj₂
    subst w
    subst w₂
    rcases extensions mode a h hs with hb | ⟨v, hok⟩
    · rw [hb, Option.some.injEq] at he
      subst O
      exact hm.elim
    · rw [hok, Option.some.injEq] at he
      subst O
      have hv : h' = v := Nat.add_right_cancel (hj'.trans (result_eq hm))
      have hb : B = ∅ := Finset.subset_empty.mp (by rwa [supp_pair] at hB)
      subst B
      subst v
      exact ⟨h' + g₂, _, rfl, hok g₂, rfl⟩

theorem halt_no_step (mode : Halt) {w w' : ℕ} {B : Finset ℤ} {b : Unit} :
    ¬ (machine mode).ActStep ⟨.halt, ()⟩ w B b w' := by
  rintro ⟨O, he, hm, _⟩
  cases mode with
  | fault => cases he
  | block =>
    have e : ∅ = O := Option.some.inj he
    subst O
    exact hm

end Silmaril.Proofs.SSA.PoolBisimCounter
