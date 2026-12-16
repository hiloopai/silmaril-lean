module

public import Silmaril.SSA.NonblockingPaths.Reset.Defs
public import Silmaril.SSA.NonblockingPaths.Op.Thms

/-! # The reset has a unique successor but cannot leave a positive frame intact -/

public section

namespace SSA.NonblockingPaths.Reset.Proofs

open Nom SepAlg Machine
open scoped Silmaril.SSA.PoolBisimCounter
open Silmaril.SSA.PoolBisimCounter (result)

private theorem supp_pair (b : Unit) (w : ℕ) : supp (𝔸 := ℤ) (b, w) = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem equivariant : machine.Equivariant := by
  intro π a w
  have fixed : π • result 0 = result 0 :=
    supp_supports _ π (by simp [result, Res.supp_mk, supp_pair])
  simp only [machine, Option.map_some, Set.image_singleton, fixed]

theorem noInvent : machine.NoInvent := by
  intro a w O he o ho
  cases Option.some.inj he
  rw [Set.mem_singleton_iff.mp ho, result, Res.supp_mk, supp_pair]
  exact Finset.empty_subset _

theorem step_iff {w v : ℕ} {B : Finset ℤ} {d : Tree sig.R Unit} :
    machine.Step (Tree.op reset) w B d v ↔ B = ∅ ∧ d = Tree.ret () ∧ v = 0 := by
  rw [step_op_iff]
  constructor
  · rintro ⟨O, b, he, hm, sub, _, _, hd⟩
    cases Option.some.inj he
    obtain ⟨π, hv, _⟩ := Res.mk_eq_mk.mp (Set.mem_singleton_iff.mp hm)
    rw [supp_pair] at sub
    exact ⟨Finset.subset_empty.mp sub, hd, congrArg Prod.snd hv⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, (), rfl, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, rfl⟩

theorem enabled_iff {w g : ℕ} {F : Finset ℤ} : Op.EnabledIn machine reset w g F ↔ g = 0 := by
  constructor
  · rintro ⟨_, _, _, h', st, j, _⟩
    rw [(step_iff.mp st).2.2] at j
    exact (Nat.add_eq_zero_iff.mp j).2
  · rintro rfl
    exact ⟨∅, (), 0, 0, step_iff.mpr ⟨rfl, rfl, rfl⟩, rfl, Finset.disjoint_empty_left _⟩

theorem runs_of_ne_zero {h h' g : ℕ} {D B N : Finset ℤ} {c d : Tree sig.R Unit}
    {q q' : (Op.stationary ℤ g).Q} (hg : g ≠ 0)
    (r : machine.ARuns (Op.stationary ℤ g) D c h q B N d h' q') (hc : c = Tree.op reset) :
    B = ∅ ∧ N = ∅ ∧ d = Tree.op reset ∧ h' = h := by
  cases r with
  | refl => exact ⟨rfl, rfl, hc, rfl⟩
  | move m => exact m.elim
  | step _ st j _ _ =>
    subst c
    rw [(step_iff.mp st).2.2] at j
    exact (hg (Nat.add_eq_zero_iff.mp j).2).elim

theorem mayReset_nb (D : Finset ℤ) (h : ℕ) : mayReset.psiNb Unit D (Tree.op reset) h := by
  apply Op.psiNb_iff.mpr
  intro g w hj F
  refine ⟨∅, (), w, h, ?_, hj, Finset.disjoint_empty_left _⟩
  exact step_op_iff.mpr ⟨_, (), rfl, Or.inr rfl, Finset.empty_subset _,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩

theorem mayReset_not_persistent : ¬ mayReset.PersAct reset := by
  intro hp
  obtain ⟨h', hj⟩ := hp.frame (h := 0) (g := 1) (w := 1) (B := ∅) (b := ()) (w' := 0)
    (Option.some_ne_none _) rfl rfl (Or.inl rfl) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  exact Nat.one_ne_zero (Nat.add_eq_zero_iff.mp hj).2

end SSA.NonblockingPaths.Reset.Proofs
