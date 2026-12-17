module

import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Thms
import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA.Thms
import all tests.ssa.«forward-chain».Takes

/-! A growing observer heap in Neel Krishnaswami's standard SC model.
Independent Silmaril client. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vcf4d4394.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg _root_.SSA.Pool.RoundNames
open _root_.SSA.Pool.RoundNames.Receipt.Cache (Resource Formula frame publication result)
open _root_.SSA.V79f482db.SC.Pool (TakeChain)
open _root_.SSA.V12a1dcfa.SC.Pool.Examples (init finish payload oneJoin)
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat

abbrev cell (a : Nat) : Resource := (Heap.single a (.num 7), (emp : Resource).2)

private theorem forgetSides {S : ActSig} {σ σ' : Cfg Nat S (Heap Nat) Formula PUnit}
    {g g' : Resource} {PL PT PL' PT' : Finset Nat}
    (chain : TakeChain Std.Fml.sem σ g PL PT σ' g' PL' PT') :
    RawChain Std.Fml.sem σ g σ' g' := by
  induction chain with
  | nil => exact .nil
  | cons kind move _ _ _ _ ih => exact .cons kind move ih

/-- A stopped thread can still be joined after attaching a fresh
cell to the observer handle. The same cell remains with the payload. -/
theorem joinWithFrame : init ≠ finish ∧
    ∃ a before after locks threads,
      Join frame (cell a) before ∧ Join payload (cell a) after ∧
      TakeChain Std.Fml.sem init before ∅ {0} finish after locks threads ∧
      Fits Std.Fml.sem finish after := by
  constructor
  · intro eq
    have first : init.th.val 0 = some (result, .stopped payload) :=
      FMap.val_insert_self _ _ _
    have last : finish.th.val 0 = none := FMap.val_erase_self _ _
    rw [eq, last] at first
    cases first
  obtain ⟨_, _, _, z, fit⟩ := publication (.name 4)
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset z.1.dom
  let total : Resource := (z.1.set a (.num 7), z.2)
  have heap : Join z (cell a) total := ⟨Heap.join_single fresh _, join_emp _⟩
  obtain ⟨p, parts, join⟩ := Cfg.take_env fit.prod
  obtain ⟨before, start, whole⟩ := join_assoc (join_comm join) heap
  have rem : BigJoin (init.part before) (init.slots.erase .env) p := Cfg.env_others parts
  have prod : BigJoin (init.part before) init.slots total := by
    rw [← Finset.insert_erase Cfg.env_mem_slots]
    exact .insert (Finset.notMem_erase _ _) rem (join_comm whole)
  have fit' := SSA.Ve4af7af9.SC.Pool.FitsAt.reenv fit prod rfl
  obtain ⟨after, pl, pt, joined, chain, final⟩ :=
    RawChain.frame (forgetSides oneJoin) start ⟨_, fit'⟩ ∅ {0}
  exact ⟨a, before, after, pl, pt, start, joined, chain, final⟩

end
end SSA.Vcf4d4394.SC.Pool.Examples
