module

import Silmaril.SSA.KrishnaswamiUnifRuns.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.Krishnaswami.Run.Sim.Thms
meta import Lean.Elab.Command

/-!
# Neel Krishnaswami's loop uniformity rules on runs

Silmaril client, 2026-12-17. See `docs/ssa/ssa-v2/comparisons/krishnaswami-unif-runs.md`.
-/

-- Check the source spellings, the owner of each declaration and the unchanged stage 1 types.
open Lean in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/unif-runs-names.tsv"
  unless rows.size == 27 do throwError "Expected 26 public declarations"
  let moved := `Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifR.Thms
  let root := `Silmaril.SSA.KrishnaswamiUnifRuns.Thread
  let owner (n : Name) := (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [source, target, change, mod] := row.splitOn "\t" | throwError "Malformed row"
    let n := target.toName
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent source.toName)
    unless actual == n && !seen.contains n do throwError "Wrong or repeated target for {source}"
    seen := seen.insert n
    let file := if change == "reproved" then `PoolUnifR else `PoolUnifRuns
    unless mod.toName == `SSA.SC.Thread ++ file do throwError "Wrong source file for {source}"
    match change with
    | "moved" =>
      unless n == `SSA.Pool.stuck_botCut && owner n == some moved do throwError "Wrong move"
    | "reproved" =>
      let old := source.toName.replacePrefix `SSA.SC `SSA
      let before ← getConstInfo old
      let after ← getConstInfo n
      unless owner old == some moved && owner n == some (root ++ file ++ `Thms) &&
          before.levelParams == after.levelParams && before.type == after.type do
        throwError "Changed stage 1 signature or owner for {n}"
    | "added" =>
      let .str _ short := n | throwError "Expected a named declaration"
      let suffix :=
        if n == `SSA.Pool.UnifHypR then `Defs
        else if [`loopHyp, `loopHyp', `unif_runs, `unif'_runs].contains short.toName then `Thms
        else `Finite.Thms
      unless owner n == some (root ++ file ++ suffix) do throwError "Wrong owner for {n}"
    | _ => throwError "Unknown change for {n}"
  let h := `SSA.Pool.UnifHypR
  for field in [`mk, `rec] ++ (getStructureFields env h).toList do
    let src := `SSA.SC.Pool.UnifHypR ++ field
    let n ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent src)
    unless n == h ++ field && owner n == owner h do throwError "Wrong target or owner for {src}"

namespace SSA.Std.UnifRunsExample

open Nom SepAlg Ref Pool
open scoped ProdAlg
noncomputable section

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev One := PUnit.{1}
private abbrev State (X : Type) := X ⊕ One
private abbrev Body (N X : Type) [DecidableEq N] [Infinite N] :=
  State X → Tree (thrSigF N (Fml N) (modelD16 N).sig).R (One ⊕ State X)

-- Run one feedback round from the left tag, then exit from the right tag.
private def tick (X : Type) : Body N X
  | .inl _ => .ret (.inr (.inr .unit))
  | .inr _ => .ret (.inl .unit)

private def eraseName : State N → State One
  | .inl _ => .inl .unit
  | .inr u => .inr u

private theorem supported {X : Type} [Nominal N X] :
    FunSupports (↑(∅ : Finset N) : Set N) (tick (N := N) X) := by
  rintro π _ (x | y) <;> rw [tick, Tree.smul_ret] <;> rfl

private theorem tick_valid {X : Type} [Nominal N X] (D : Finset N) (x : State X)
    (p : Part N (Heap N) (Fml N)) :
    ValidRuns (modelD16 N).Mt (thrD16 N).sem (fun _ => sumPost Set.univ Set.univ)
      (fun _ => ∅) D (tick X x) p := by
  cases x <;> refine ValidRuns.ret (fun π _ => ?_) (fun _ _ => trivial)
  all_goals
    rw [Tree.smul_ret]
    rfl

private theorem hyp :
    UnifHypR (modelD16 N).Mt (thrD16 N).sem (fun _ => Set.univ) (fun _ => Set.univ)
      ∅ (tick N) (tick One) eraseName where
  hW := Heap.w1
  hM := ModelD16.mt_persAct localActD16 Heap.w1
  hE := mt_equivariantD16
  hI := mt_noInventD16
  hsem := (thrD16 N).sem_smul
  hJ := fun _ _ _ => Set.Subset.rfl
  hJ' := fun _ _ _ => Set.Subset.rfl
  hcs := supported
  hcs' := supported
  hτs := by rintro π _ (x | y) <;> rfl
  hc := fun D x p _ _ _ => tick_valid D x p
  hc' := fun D x p _ _ _ => tick_valid D x p
  hτJ := fun _ _ _ _ => trivial

private theorem body_order (D : Finset N) (x : State N) (p : Part N (Heap N) (Fml N)) :
    EquivRet (modelD16 N).Mt (thrD16 N).sem D
      (Tree.bind (tick N x) (Tree.rmap eraseName)) (tick One (eraseName x)) p := by
  have same : Tree.bind (tick (N := N) N x) (Tree.rmap eraseName) = tick One (eraseName x) := by
    cases x <;> rw [tick, Tree.ret_bind] <;> rfl
  rw [same]
  have v : ValidRuns (modelD16 N).Mt (thrD16 N).sem (fun _ => Set.univ)
      (fun _ => ∅) D (tick One (eraseName x)) p :=
    (tick_valid D (eraseName x) p).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  exact ⟨LeR.refl v, LeR.refl v⟩

private theorem entry (a : N) :
    Supports (↑({a} : Finset N) : Set N)
      (Tree.ret (Sum.inl a) : Tree (thrSigF N (Fml N) (modelD16 N).sig).R (State N)) := by
  intro π fix
  rw [Tree.smul_ret]
  change Tree.ret (Sum.inl (π a)) = _
  rw [fix a (Finset.mem_singleton_self a)]

-- No name retention is required for either forward finite observation.
example (a : N) :
    ShowsFinS (modelD16 N).Mt (thrD16 N).sem (fun _ => ∅) {a}
      (Tree.dagger (tick N) (.inl a)) (Tree.dagger (tick One) (.inl .unit)) emp :=
  showsFin_unif_runs hyp (fun D x p _ _ _ => (body_order D x p).1)
    (Finset.empty_subset _) (entry a) trivial

-- In the reverse direction all five observations transfer at the same entry.
example (a : N) :
    LeRet (modelD16 N).Mt (thrD16 N).sem {a}
      (Tree.dagger (tick One) (.inl .unit)) (Tree.dagger (tick N) (.inl a)) emp :=
  LeRet.unif'_runs hyp (fun D x p _ _ _ => (body_order D x p).2)
    (Finset.empty_subset _) (entry a) trivial

-- The map genuinely drops a name at the empty part.
example (a : N) :
    ¬ KeepsNames (∅ : Finset N) (Set.univ : Set (State N × Part N (Heap N) (Fml N))) eraseName := by
  intro keeps
  have test := keeps (Sum.inl a) emp trivial
  change supp (𝔸 := N) (Sum.inl a : State N) ⊆
    ∅ ∪ supp (Sum.inl PUnit.unit : State One) ∪ supp (emp : Part N (Heap N) (Fml N)) at test
  rw [Res.supp_inl, supp_name, Res.supp_inl, supp_punit, NomSepAlg.supp_emp] at test
  simpa using test (Finset.mem_singleton_self a)

-- Now admit only the named entry and its successor, and keep the name in sd.
private def atName (a : N) : Set (State N × Part N (Heap N) (Fml N)) :=
  {s | s.1 = .inl a ∨ s.1 = .inr .unit}

private theorem fixedHyp (a : N) :
    UnifHypR (modelD16 N).Mt (thrD16 N).sem (Machine.namesPost (atName a)) (fun _ => Set.univ)
      {a} (tick N) (tick One) eraseName := by
  have h := hyp (N := N)
  have inc : (↑(∅ : Finset N) : Set N) ⊆ ↑({a} : Finset N) := Finset.coe_subset.2 (Finset.empty_subset _)
  refine { h with
    hJ := fun _ _ sub _ hm => ⟨hm.1, hm.2.trans sub⟩
    hcs := h.hcs.mono inc
    hcs' := h.hcs'.mono inc
    hτs := h.hτs.mono inc
    hc := ?_
    hc' := fun D x p _ _ _ => tick_valid D x p
    hτJ := fun _ _ _ _ => trivial }
  rintro D (x | u) p _ _ hm
  · exact ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl)
      (fun _ sub => ⟨Or.inr rfl, hm.2.trans sub⟩)
  · exact ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl) (fun _ _ => trivial)

-- At that same entry even the name-erasing map now qualifies for mutual refinement.
example (a : N) :
    EquivRet (modelD16 N).Mt (thrD16 N).sem {a}
      (Tree.dagger (tick N) (.inl a)) (Tree.dagger (tick One) (.inl .unit)) emp := by
  refine SSA.SC.Pool.EquivRet.unif_runs (fixedHyp a) ?_ ?_ (fun D x p _ _ _ => body_order D x p)
    Finset.Subset.rfl (entry a) ⟨Or.inl rfl, ?_⟩
  · rintro π fix x p (h | h)
    · change x = Sum.inl a at h
      subst x
      left
      change Sum.inl (π a) = _
      rw [fix a (Finset.mem_singleton_self a)]
    · change x = Sum.inr PUnit.unit at h
      subst x
      exact Or.inr rfl
  · rintro x p (h | h)
    · change x = Sum.inl a at h
      rw [h, Res.supp_inl, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    · change x = Sum.inr PUnit.unit at h
      rw [h, Res.supp_inr, supp_punit]
      exact Finset.empty_subset _
  · rw [NomSepAlg.supp_emp]
    exact Finset.empty_subset _

end

end SSA.Std.UnifRunsExample
