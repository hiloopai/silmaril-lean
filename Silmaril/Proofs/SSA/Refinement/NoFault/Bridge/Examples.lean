module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Examples.Defs

/-! Independent examples of (O1)–(O3) of **Neel Krishnaswami**'s
*ssa-v2*, `notes/concurrent/refinement.md` §4.12, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NoFault.Examples

open Pool Nom SepAlg Machine.DetCounter Observations.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

namespace BridgeProofs

private theorem precise : Precise sem PUnit.unit := fun _ _ _ a b _ _ => a.trans b.symm

private theorem lock_return (Sp : Finset ℕ → Set (Part ℕ World PUnit)) (D : Finset ℕ)
    (p : Part ℕ World PUnit) :
    NoFault.EquivS (mach ℕ) sem Sp D temporary (Tree.ret PUnit.unit) p := by
  have ret : Domain (mach ℕ) sem Sp D (Tree.ret PUnit.unit) p :=
    Domain.of_safe (Machine.safeD_retRev (fun π _ => Tree.smul_ret π PUnit.unit) (Set.mem_univ _))
  have support := Examples.temporary_equiv.1.left.supports.mono (Finset.empty_subset D)
  have temp := Domain.newlock_destroy ret support precise ⟨emp, p, rfl, join_comm (join_emp p)⟩
  exact NoFault.EquivS.newlock_destroy tok_w1 mach_equivariant sem_equivariant temp ret

theorem twoLocks_equiv :
    NoFault.EquivS (mach ℕ) sem (fun _ => ∅) ∅ twoLocks twoReturns owned := by
  have locks : Domain (mach ℕ) sem (fun _ => ∅) ∅ twoLocks owned := by
    apply Domain.fork tok_w1 mach_persAct mach_equivariant mach_noInvent sem_equivariant
      (Tree.supports_node_const (fun _ _ => rfl) Examples.temporary_equiv.1.left.supports)
      precise ⟨emp, owned, rfl, join_comm (join_emp owned)⟩
    · exact fun _ _ _ _ _ _ => (lock_return _ _ _).1.left
    · exact fun _ _ _ _ _ _ _ _ => (lock_return _ _ _).1.left
  constructor
  · exact NoFault.LeS.fork tok_w1 mach_persAct mach_equivariant mach_noInvent sem_equivariant
      locks domain (fun _ _ _ _ _ _ => (lock_return _ _ _).1)
      (fun _ _ _ _ _ _ _ _ => (lock_return _ _ _).1)
  · exact NoFault.LeS.fork tok_w1 mach_persAct mach_equivariant mach_noInvent sem_equivariant
      domain locks (fun _ _ _ _ _ _ => (lock_return _ _ _).2)
      (fun _ _ _ _ _ _ _ _ => (lock_return _ _ _).2)

theorem child_gap :
    let u := ({0, 1}, Cfg.one Tbl.nil 0 twoReturns owned none, PUnit.unit)
    Free (mach ℕ) sem idle u ∧ ¬ FreeQ (mach ℕ) sem (only 0 (fun _ => Set.univ)) idle u := by
  obtain ⟨start, fit, _, _, run, result⟩ := child_result
  refine ⟨domain.free idle _ _ _ _ _ (Finset.empty_subset _) start (stopOk_empty _) fit, ?_⟩
  intro h
  have no := ((h _ run.reach).2 _ _ _ result).1
  cases no

end BridgeProofs

end SSA.Refinement.NoFault.Examples
