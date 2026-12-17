module

import Silmaril.SSA.KrishnaswamiLawRuns.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-!
# Neel Krishnaswami’s SC pool laws on valid runs

Silmaril client for *ssa-v2* at `85c8a51549491e30ec0193ed6b5333229ba071b8`.
See `docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md`.
-/

-- Check the new spellings, module ownership and which premises changed.
open Lean in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/law-runs-names.tsv"
  unless rows.size == 22 do throwError "Expected 21 declarations"
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [src, dst, change, file] := row.splitOn "\t" | throwError "Malformed name table"
    let n := dst.toName
    let short := src.toName.replacePrefix `SSA.SC.Pool .anonymous
    let topic := file.toName.replacePrefix `SSA.SC.Thread .anonymous
    let header := `Silmaril.SSA.KrishnaswamiLawRuns.Thread ++ topic ++ `Thms
    let owner := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let info ← getConstInfo n
    unless n == `SSA.LawRuns.SC.Pool ++ short && owner == some header &&
        !seen.contains n do throwError "Wrong declaration or owner for {src}"
    seen := seen.insert n
    if change == "added" || topic == `PoolLawDetachR then
      let resolved ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent src.toName)
      unless resolved == n do throwError "Wrong public alias for {src}"
    match change with
    | "added" =>
      unless topic == `PoolLawRuns || short == `nd_sreach_of do throwError "Unexpected addition {n}"
    | "weakened" =>
      let ty := info.type.getUsedConstantsAsSet
      unless ty.contains `SSA.Machine.SafeDFRev && ty.contains `SSA.SafeRelD &&
          !ty.contains `SSA.Machine.SafeDRev do throwError "Expected one unfolding at {n}"
    | "reproved" =>
      let old := if short == `nd_sreach then `nd_sreachRev else short.replacePrefix `LeS `LeSRev
      let prev ← getConstInfo (`SSA.Pool ++ old)
      unless info.levelParams == prev.levelParams && info.type == prev.type do
        throwError "Changed threadwise signature at {n}"
    | _ => throwError "Unknown change for {n}"

namespace SSA.Std.LawRunsExample

open Nom SepAlg Ref Pool
open scoped ProdAlg
noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev Code (A : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSigF A (Fml A) (modelD16 A).sig).R PUnit.{1}

private def roundTrip (a : A) : Code A :=
  newlockN (Fml.ptAnyF a) fun ℓ => destroyN ℓ (.ret .unit)

private def heapPart (a : A) (n : ℕ) := statePart (Heap.single a (Val.num n))

private theorem owns (a : A) (n : ℕ) : heapPart a n ∈ (thrD16 A).sem (Fml.ptAnyF a) :=
  Body.mem_sem_ptAny.2 ⟨_, rfl⟩

private theorem unitSupported (D : Finset A) : Supports (↑D : Set A) (.ret .unit : Code A) :=
  fun π _ => Tree.smul_ret π _

-- The lock protects a cell with an unspecified value. Both trees are valid with unrestricted results.
private theorem cancel {D : Finset A} {a : A} (ha : a ∈ D) (n : ℕ) :
    EquivRet (modelD16 A).Mt (thrD16 A).sem D (roundTrip a) (.ret .unit) (heapPart a n) := by
  have hs : (modelD16 A).Mt.SafeDRev (thrD16 A).sem (fun _ => Set.univ) (fun _ => ∅)
      D (roundTrip a) (heapPart a n) :=
    safeD_newlock_destroy_ret (thr_preciseD16 _) (owns a n) (join_emp _)
      (supports_ptAnyF ha) (unitSupported D)
  exact SC.Pool.EquivR.newlock_destroy_runs Heap.w1 (ModelD16.mt_equivariant equivariantD16)
    (thrD16 A).sem_smul (hs.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl))
    (ValidRuns.ret (unitSupported D) (fun _ _ => trivial))

-- The order transfers the stronger postcondition of the bare return.
private theorem postOnRuns {D : Finset A} {a : A} (ha : a ∈ D) (n : ℕ) :
    ValidRuns (modelD16 A).Mt (thrD16 A).sem (fun _ => {e | e.2 = heapPart a n})
      (fun _ => ∅) D (roundTrip a) (heapPart a n) :=
  (EquivR.validRuns_iff Heap.w1 (fun _ _ _ _ _ _ h => h) (cancel ha n)).2
    (ValidRuns.ret (unitSupported D) (fun _ _ => rfl))

-- Exhibit a run to the return node beside any disjoint idle heap.
private theorem reachesReturn (a t : A) (D : Finset A) (n : ℕ) {f w : Heap A}
    (hj : Join (Heap.single a (Val.num n)) f w) :
    ∃ D', D ⊆ D' ∧
      (sys (modelD16 A).Mt (thrD16 A).sem (Pool.Env.still PUnit.{1} (statePart f))).SReach
        (D, Cfg.one Tbl.nil t (roundTrip a) (heapPart a n) none, .unit)
        (D', Cfg.one Tbl.nil t (.ret .unit) (heapPart a n) none, .unit) :=
  SC.Pool.nd_sreach_of ⟨thr_preciseD16 _, heapPart a n, emp, owns a n, join_emp _⟩
    ⟨_, fitsAt_one hj⟩

-- Threadwise safety for the exact postcondition would have to accept n + 1 at destroy.
private theorem notThreadwise (a : A) (D : Finset A) (n : ℕ) :
    ¬ (modelD16 A).Mt.SafeDRev (thrD16 A).sem (fun _ => {e | e.2 = heapPart a n})
      (fun _ => ∅) D (roundTrip a) (heapPart a n) := by
  intro hs
  obtain ⟨hP, pR, p₀, hpR, hj, hk⟩ := hs.unfold.newlock (Fml.ptAnyF a) _ rfl
  obtain rfl : pR = heapPart a n :=
    hP _ _ _ hpR (owns a n) (Sub.of_join_left hj) (Sub.of_join_left (join_emp _))
  obtain rfl : p₀ = emp := join_cancel (join_comm hj) (join_comm (join_emp _))
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset D
  have hd := hk ℓ hℓ _ (join_comm (join_emp _))
  obtain ⟨R, rest, hcell, hr⟩ := hd.unfold.destroy ℓ _ rfl
  obtain rfl : R = Fml.ptAnyF a :=
    (cell_sub_full (Sub.of_join_right hcell) (FMap.val_single_self _ _)).1
  obtain rfl : rest = emp := join_cancel hcell (join_comm (join_emp _))
  have he := (hr _ (owns a (n + 1)) _ (join_comm (join_emp _))).unfold.ret .unit rfl
  change heapPart a (n + 1) = heapPart a n at he
  have hval := congrArg (fun p => p.1.val a) he
  simp [heapPart, statePart, single_val_self] at hval

end
end SSA.Std.LawRunsExample
