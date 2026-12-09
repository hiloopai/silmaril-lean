module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics Preexec WitnessSmt RankedReplay GuardValue
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {w : Choices (a.rows.length+1)} {z : Choices (ids (preexec a l tid)).length}
  {ρ : Silmaril.Logic.Smt.Model}

theorem emittedProof (a : Ranked.Projection q slot) (u : Inputs) (r : Rank a.rows.length)
    (path : CoreAdapter.Path) (k : Nat) (hp : a.path r = (.reader,path)) (hk : u.uid path = some k)
    (unique : ∀ r' : Rank a.rows.length, (a.path r').1 = .reader → u.uid (a.path r').2 = some k → r' = r) :
    emitted a u k = some (rankId r) := by
  let good := fun r' : Rank a.rows.length => (a.path r').1 == .reader && u.uid (a.path r').2 == some k
  have hit : good r = true := by simp [good,hp,hk]
  have result : (List.finRange (a.rows.length+1)).find? good = some r := by
    cases hf : (List.finRange (a.rows.length+1)).find? good with
    | none => exact (List.find?_eq_none.mp hf r (List.mem_finRange r) hit).elim
    | some r' =>
      have found := List.find?_some hf
      simp only [good,Bool.and_eq_true,beq_iff_eq] at found
      rw [unique r' found.1 found.2]
  change ((List.finRange (a.rows.length+1)).find? good).map rankId = _
  rw [result]
  rfl

theorem selectedLocalProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    selectedRead g (g.lift w) = some (valuation a).guard := by
  rw [selectedRead,(g.liftReadSources pass).1]
  exact (g.liftOperands pass).2.1

theorem selectedPinnedProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w)
    (agree : g.ActiveReadAgreement ρ z w) :
    z.rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
    selectedRead g z = some (valuation a).guard := by
  have gr := guardRankRole a tid
  have eq := agree.operands a.guardRank gr.1 gr.2
  dsimp only at eq
  refine ⟨?_,?_⟩
  · rw [agree.selector a.guardRank gr.1 gr.2,(a.readSources pass).1]
  · rw [selectedRead,eq.2,(a.readValues tid).1]
    rfl

theorem siteGuardProof (s : {s : Site // s.literal = q.body.spine.reader.compare})
    {lo hi : Int} (h0 : lo ≤ 0) (h1 : 1 ≤ hi)
    (hz : GuardBinding.Semantics.Decision.InRange lo hi (valuation a).guard)
    (hk : GuardBinding.Semantics.Decision.InRange lo hi q.body.spine.reader.compare) :
    s.val.value lo hi (.specified (valuation a).guard) = some (Ranked.taken q.body.spine a.initValue) := by
  by_cases h : (valuation a).guard = q.body.spine.reader.compare <;>
    simp [Site.value,s.property,h0,h1,hz,hk,normalized_eq,show Ranked.taken q.body.spine a.initValue =
      ((valuation a).guard == q.body.spine.reader.compare) from rfl,h]

theorem inventoryProof (a : Ranked.Projection q slot) (tid : Nat) :
    (inventory a tid).map Prod.fst = (a.prefixRanks ++ [a.guardRank,a.yesRank,a.noRank,a.resultRank]).map rankId ∧
    ((inventory a tid).filter Prod.snd).map Prod.fst =
      (a.prefixRanks ++ [a.guardRank,a.armRank,a.resultRank]).map rankId := by
  constructor
  · simp [inventory,a.staticRanks,List.map_map,Function.comp_def]
  · rw [← a.activeRows tid]
    simp only [inventory,List.filter_map,List.map_map,Function.comp_def]
    rw [Carrier.rows,List.finRange_succ,List.filter_cons]
    simp only [bne_self_eq_false,Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h (x : Fin a.rows.length) : (x.succ != 0) = true := by simp
    simp [List.filter_map,List.map_map,Function.comp_def,h]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
