module

public import Silmaril.SSA.QuotientIteration.Positive.Defs

public section

namespace Silmaril.SSA.QuotientIteration.Positive.Proofs

open _root_.SSA Nom PoolBisimCounter Fork
open scoped PoolBisimCounter

private theorem known (D : Finset ℤ) : Supports (↑D : Set ℤ) advance := by
  intro π _
  unfold advance
  erw [Tree.smul_node_mk]
  congr 1
  funext r
  exact Tree.smul_ret π _

private theorem val_left : (step (.inl ())).val = advance := Tree.fs_val (known ∅)

theorem support : FunSupports (↑(∅ : Finset ℤ) : Set ℤ) (fun x => (step x).val) := by
  rintro π h (⟨⟩ | ⟨⟩)
  · change π • (step (.inl ())).val = (step (.inl ())).val
    rw [val_left]
    exact known ∅ π h
  · exact Tree.smul_ret π _

theorem safe (e : Typed.Entry ∅ (pos PC)) :
    M.SafeD sem (Typed.Round (pos Unit) (pos PC)) (fun _ => ∅) e.names (step e.input).val e.part := by
  rcases e with ⟨D, ⟨⟩ | ⟨⟩, p, _, _, hp⟩
  · change 0 < p.1 at hp
    change M.SafeD _ _ _ D (step (.inl ())).val p
    rw [val_left]
    apply Machine.safeD_base (known D)
    intro g w hj
    change p.1 + g = w at hj
    have nz : w ≠ 0 := by omega
    refine ⟨by simp [M, machine, nz], ?_⟩
    rintro B b w' ⟨O, eq, mem, _⟩ _
    have hout : O = {result w} := by simpa [M, machine, nz] using eq.symm
    rw [hout, Set.mem_singleton_iff] at mem
    obtain ⟨π, v, _⟩ := Res.mk_eq_mk.mp mem
    have ev : w' = w := congrArg Prod.snd v
    subst w'
    exact ⟨p.1, hj, Machine.safeD_ret (fun π _ => Tree.smul_ret π _) hp⟩
  · exact Machine.safeD_ret (fun π _ => Tree.smul_ret π _) hp

theorem first_loop : (FsTree.dagger step (.inl ())).val = perform .check (Tree.ret ()) := by
  have adm : FsTree.Adm step := ⟨∅, support⟩
  let go : Unit ⊕ PC → Code Unit := Sum.elim FsTree.ret (FsTree.dagger step)
  have hg : FsTree.Adm go := FsTree.adm_elim FsTree.adm_ret (FsTree.adm_dagger adm)
  have exit : FsTree.dagger step (.inr ()) = FsTree.ret () := by
    rw [FsTree.dagger_fix _ adm]
    exact FsTree.ret_bind (.inl ()) hg
  rw [FsTree.dagger_fix _ adm, FsTree.bind_val _ hg, val_left]
  unfold advance perform
  erw [Tree.bind_node]
  congr 1
  funext r
  rw [Tree.ret_bind]
  exact congrArg Subtype.val exit

theorem safe_iff (D : Finset ℤ) (p : Share) :
    M.SafeD sem (pos Unit) (fun _ => ∅) D (FsTree.dagger step (.inl ())).val p ↔ 0 < p.1 := by
  constructor
  · intro h
    rw [first_loop] at h
    have hz := (h.unfold.base .check () _ rfl 0 p.1 (Nat.add_zero _)).1
    by_contra h'
    have hn : p.1 = 0 := by omega
    exact hz (by simp [M, machine, hn])
  · intro h
    let f : Typed.Family M sem ∅ (pos PC) (Typed.Round (pos Unit) (pos PC)) := ⟨step, support, safe⟩
    exact f.dagger.safe ⟨D, .inl (), p, Finset.empty_subset D, (fun _ _ => rfl), h⟩

end Silmaril.SSA.QuotientIteration.Positive.Proofs
