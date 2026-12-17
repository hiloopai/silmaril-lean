module

import Silmaril.SSA.RunCong.Bind.Thms
import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
meta import Lean.Elab.Command

/-!
# Using Neel Krishnaswami's stage 2 sequencing rule

Silmaril client, 2026-12-17. See `docs/ssa/ssa-v2/comparisons/run-cong-bind.md`.
-/

-- Both spellings must lead to the same constant in the expected header.
open Lean in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/bind-runs-names.tsv"
  unless rows.size == 30 do throwError "Expected the 29 source declarations"
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [source, target, "added", origin] := row.splitOn "\t" | throwError "Invalid row"
    let n := target.toName
    unless source.toName == n.replacePrefix `SSA.Pool `SSA.SC.Pool && !seen.contains n do
      throwError "Invalid or repeated name {n}"
    seen := seen.insert n
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent source.toName)
    unless actual == n do throwError "Unexpected target {actual} for {source}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner of {n}"
    let kind := if n == `SSA.Pool.SyncC || n == `SSA.Pool.SyncV then `Defs else `Thms
    let owner := origin.toName.replacePrefix `SSA.SC `Silmaril.SSA.KrishnaswamiBindRuns ++ kind
    unless env.header.moduleNames[idx.toNat]! == owner do throwError "Wrong owner of {n}"
  for name in [`SSA.Pool.SyncC, `SSA.Pool.SyncV] do
    let .inductInfo info ← getConstInfo name | throwError "Expected inductive {name}"
    let fields := if isStructure env name then (getStructureFields env name).toList.map (name ++ ·) else []
    for n in info.ctors ++ [name ++ `rec] ++ fields do
      let source := n.replacePrefix `SSA.Pool `SSA.SC.Pool
      let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent source)
      unless actual == n && env.getModuleIdxFor? n == env.getModuleIdxFor? name do
        throwError "Wrong target or owner for {source}"

namespace SSA.Std

open Nom Ref Pool
open scoped ProdAlg

variable {A Y : Type} [DecidableEq A] [Infinite A] [Nominal A Y] {D : Finset A} {l : A}

local notation "zeroCell" => statePart (Heap.single l (Val.num 0))

-- N5 returns the original zero cell although its join annotation allows any value.
-- Check the two tails once at that cell. No other post-join value is needed.
example (hl : l ∈ D) {c c' : Tree (thrSigF A (Fml A) (modelD16 A).sig).R Y}
    (h : LeRet (modelD16 A).Mt (thrD16 A).sem D c c' zeroCell) :
    LeRet (modelD16 A).Mt (thrD16 A).sem D
      (Tree.bind (n5 l) (fun _ => c)) (Tree.bind (n5 l) (fun _ => c')) zeroCell ∧
    ¬ (modelD16 A).Mt.SafeDRev (thrD16 A).sem (n5Post l) (fun _ => ∅) D (n5 l) zeroCell := by
  refine ⟨?_, n5_not_safeD l D⟩
  refine LeR.bind_right_runs Heap.w1 (ModelD16.mt_persAct localActD16 Heap.w1)
    mt_equivariantD16 mt_noInventD16 (thrD16 A).sem_smul
    (fun π fix _ => h.valid.sup π fix) (fun π fix _ => h.valid'.sup π fix)
    (Finset.Subset.refl D) (n5_validRuns hl) ?_
  intro K z r sub _ mid
  have eq : r = zeroCell := mid
  rw [eq]
  exact h.mono sub

end SSA.Std
