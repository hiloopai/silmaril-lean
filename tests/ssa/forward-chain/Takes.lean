module

import Silmaril.SSA.KrishnaswamiForwardChain.Thread.PoolLazyS4Chain.Thms
import Silmaril.SSA.RoundNames.CachedName.Thms

/-! Replay a nonempty probe chain in Neel Krishnaswami's standard
machine. The stopped thread and its heap payload come from Silmaril's
independent CachedName client. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V12a1dcfa.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg _root_.SSA.Pool.RoundNames
open _root_.SSA.Pool.RoundNames.Receipt.Cache
open _root_.SSA.V79f482db.SC.Pool (TakeChain IsTake sdDark)
open _root_.SSA.SC.Pool (SHist)
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

abbrev init := stopped (.name 4)
abbrev finish := init.withTbl (init.toTbl.thDel 0)
abbrev payload := output (.name 4)
abbrev joinLabel : MvLbl Nat (Heap Nat) Formula PUnit := .node (.join 0 payload)

/-- Joining the stopped thread collects the cell and removes its
entry from the pool side. -/
theorem oneJoin : TakeChain Std.Fml.sem init frame ∅ {0} finish payload ∅ ∅ := by
  obtain ⟨_, _, _, z, fit⟩ := publication (.name 4)
  have act : TAct Std.Fml.sem init.toTbl frame (.join 0 payload) (init.toTbl.thDel 0) payload :=
    .join 0 result _ (join_comm (join_emp _)) (FMap.val_insert_self _ _ _) (join_comm (join_emp _))
  have mv : Move Std.Fml.sem init frame joinLabel finish payload :=
    .node (.node trivial act) (Finset.disjoint_empty_left _)
  refine .cons (l := joinLabel) trivial mv (act.fitsAt_env trivial fit) ?_ ?_ .nil
  · simp
  · intro a
    simp only [Finset.notMem_empty, Finset.mem_singleton, false_iff, not_and]
    rintro rfl eq
    have old : init.th.val 0 = some (result, .stopped payload) :=
      FMap.val_insert_self _ _ _
    have new : finish.th.val 0 = none := FMap.val_erase_self _ _
    rw [new, old] at eq
    cases eq

abbrev first : SHist Nat (Heap Nat) Formula PUnit := ⟨frame, []⟩

/-- The script reaches the actual post-join pool and part. No
partial-equivariance hypothesis is needed for this replay. -/
theorem replayJoin (u : Nat) :
    ∃ last : SHist Nat (Heap Nat) Formula PUnit, first.Pre last ∧ last.part = payload ∧
      ∃ D, (sdDark machine Std.Fml.sem (SSA.SC.Pool.Env.script reserve {h | h.Pre last}) u).Reach
        ((reserve, init, first), ∅, {0}) ((D, finish, last), ∅, ∅) := by
  obtain ⟨_, _, _, fit⟩ := publication (.name 4)
  obtain ⟨last, pre, part, _, run⟩ :=
    chain_script (M := machine) Heap.w1 u oneJoin first rfl fit
  exact ⟨last, pre, part, run reserve _ (fun _ h => h) reserve⟩

end

end SSA.V12a1dcfa.SC.Pool.Examples
