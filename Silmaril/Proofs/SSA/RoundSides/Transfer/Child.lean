module

public import Silmaril.SSA.RoundSides.Transfer.Defs
public import Silmaril.Proofs.SSA.RoundSides.Transfer.Edges
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! The child and its run token in Krishnaswami's SC model. -/

namespace SSA.Pool.RoundSides.Transfer.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell Formula) × FMap Nat (Excl Formula)) := NomSepAlg.toSepAlg Nat
open Designated.SC.Std

@[expose] public section

abbrev seen := cut ∪ {2}
abbrev reserved := seen ∪ {3}
noncomputable abbrev before := single (spawn (.name 2)) dataPart
noncomputable abbrev resume := branches.{0} (.inl 3)
noncomputable abbrev forked : Config :=
  (((before.setThr 3 (.ret .unit) dataPart).withTbl (withId 3 (keyPost 2) .running)).setThr 0
    resume (hdl (Heap Nat) 3 (keyPost 2))).setTok 3 (keyPost 2)
noncomputable abbrev returned := (forked.dropThr 3).putOut 3 .unit dataPart

theorem read (r : Ready (pos seen (single load dataPart) 3)) :
    Edge (pos seen (single load dataPart) 3) (.thread 0 ∅) (pos seen before 3) := by
  obtain ⟨z, fit⟩ := r.2
  have hit : (single load dataPart).pool.val 0 = some (load, dataPart) := FMap.val_single_self _ _
  obtain ⟨_, rest, j⟩ := fit.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit))
  erw [Cfg.part_thr_of hit] at j
  have here := (Std.of_join_single (l := 4) (v := .name 2) (join_comm j.1)).1
  have rd : machine.ActStep (readA 4) z.1 ∅ (.name 2) z.1 := by
    refine ⟨{Res.mk ∅ (Val.name (2 : Nat), z.1)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    erw [mt_step, Std.step_readD16, here]
    rfl
  have st := Step.base (sem := Std.Fml.sem) (M := machine) (k := .inl Std.SEOpD16.read)
    (v := (4 : Nat)) (κ := spawn) hit rest j rd j.1
  have upd : (single load dataPart).setThr 0 (spawn (.name 2)) dataPart = before :=
    one_setThr locks _ _ _ _ _ _ _ _
  erw [upd] at st
  have hz : supp z.1 ⊆ seen := Known.supp_whole r.1 fit
  have sub : supp z.1 ∪ supp (Val.name (2 : Nat), z.1) ⊆ seen := by
    rw [supp_prod, Val.supp_eq]
    exact Finset.union_subset hz (Finset.union_subset (by decide) hz)
  exact act r st (Finset.disjoint_empty_left _) (Finset.union_eq_left.mpr sub)

theorem fork (r : Ready (pos seen before 3)) :
    Edge (pos seen before 3) (.thread 0 {3}) (pos reserved forked 3) := by
  obtain ⟨z, fit⟩ := r.2
  have hit : before.pool.val 0 = some (spawn (.name 2), dataPart) := FMap.val_single_self _ _
  have hz : 3 ∉ z.2.2.2.dom := by
    intro e
    have k : 3 ∈ keys z := Finset.mem_union_right _ e
    have bound : supp z ⊆ seen := supp_subset (Cfg.supports_prod r.1.pool
      (supports_iff_supp.mpr (r.1.env.supp_part subset_rfl r.1.state)) fit.prod)
    exact (by decide : 3 ∉ seen) (bound (keys_part _ k))
  have st : Step machine Std.Fml.sem before (script.frame 3) 0 {3} {3} forked :=
    Step.fork (κ := branches) hit (Std.precise _) data_sat (join_emp _) (by simp [before, single, Cfg.one])
      (by simp [before, single, Cfg.one]) (.fork _ _ rfl (join_comm (join_emp _))) fit.prod hz
  exact act r st (by decide) rfl

theorem ret : Step machine Std.Fml.sem forked (script.frame 3) 3 ∅ ∅ returned :=
  .ret (by simp [forked, Cfg.setThr, Cfg.setTok, Cfg.withTbl])

theorem result : returned.out.val 3 = some (.unit, dataPart) := FMap.val_insert_self _ _ _

theorem receive : Move Std.Fml.sem returned keyPart (script.line 3).label
    (waiting resume 3 (keyPost 2) .running) (script.frame 4) := by
  have ht : returned.tok.val 3 = some (keyPost 2) := FMap.val_insert_self _ _ _
  have tok : returned.tokPart 3 = runTok (Heap Nat) 3 (keyPost 2) := by rw [Cfg.tokPart, ht]; rfl
  obtain ⟨_, jp, jg⟩ := join_assoc (join_comm combined) (addRun 3 (keyPost 2))
  rw [← tok] at jp
  have mv := Move.cont (sem := Std.Fml.sem) result jp jg
  have clean : (returned.dropOut 3).dropTok 3 = waiting resume 3 (keyPost 2) .running := by
    simp only [returned, forked, before, single, waiting, Cfg.one, tokOne, Cfg.setThr,
      Cfg.setTok, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.dropOut, Cfg.dropTok,
      fmap_erase_insert_self, erase_empty]
    congr 1
    apply FMap.ext_val
    funext a
    by_cases h : a = 0 <;> by_cases k : a = 3 <;> simp [h, k]
  rw [clean, ht] at mv
  exact mv

end
end SSA.Pool.RoundSides.Transfer.Proofs
