module

import Silmaril.SSA.KrishnaswamiForkRuns.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-!
# Swapping two forks when the parent can stop

Client for Neel Krishnaswami's *ssa-v2* at `da05da6f8d7475cbe0d10f7d96104f91d302e04c`.
The first child owns a heap cell and the other owns the empty part. The parent joins both
and stops with the cell. `sameEnd` constructs one schedule and transfers its end to the
other order. See `docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md`.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/fork-runs-names.tsv"
  unless rows.size == 9 do throwError "Expected eight declarations"
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [src, dst, change, file] := row.splitOn "\t" | throwError "Malformed name table"
    let n := dst.toName
    let short := src.toName.replacePrefix `SSA.SC.Pool .anonymous
    let topic := file.toName.replacePrefix `SSA.SC.Thread .anonymous
    let kind := if short == `FFRel then `Defs else `Thms
    let header := `Silmaril.SSA.KrishnaswamiForkRuns.Thread ++ topic ++ kind
    let owner := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let info ← getConstInfo n
    unless n == `SSA.LawRuns.SC.Pool ++ short && owner == some header &&
        !seen.contains n do throwError "Wrong declaration or owner for {src}"
    seen := seen.insert n
    if change == "added" || short == `LeR.fork_fork then
      let resolved ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent src.toName)
      unless resolved == n do throwError "Wrong public alias for {src}"
    let ty := info.type.getUsedConstantsAsSet
    match change with
    | "added" =>
      unless ty.contains `SSA.Pool.ValidRuns && !ty.contains `SSA.Machine.SafeDRev do
        throwError "Expected validity on runs at {n}"
    | "revised" | "retargeted" =>
      if short == `FFRel then
        let start ← getConstInfo (n ++ `start)
        let premises := start.type.getUsedConstantsAsSet
        unless premises.contains `SSA.Pool.Sound && !premises.contains `SSA.Machine.SafeDRev do
          throwError "Expected pool soundness in {n}.start"
      else
        unless ty.contains `SSA.LawRuns.SC.Pool.FFRel && !ty.contains `SSA.Pool.FFRel do
          throwError "Wrong relation at {n}"
    | "reproved" =>
      let prev ← getConstInfo (`SSA.Pool ++ short.replacePrefix `LeS `LeSRev)
      unless info.levelParams == prev.levelParams && info.type == prev.type do
        throwError "Changed threadwise signature at {n}"
    | _ => throwError "Unknown change for {src}"

namespace SSA.Std.ForkRunsExample

open Nom SepAlg Ref Pool
open scoped ProdAlg
noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev Sg (A : Type) [DecidableEq A] [Infinite A] := thrSigF A (Fml A) (modelD16 A).sig
private abbrev Code (A : Type) [DecidableEq A] [Infinite A] := Tree (Sg A).R PUnit.{1}
private abbrev Own (A : Type) [DecidableEq A] := Part A (Heap A) (Fml A)
private abbrev stop : Code A := Machine.stopTree A (Fml A) (modelD16 A).sig PUnit.{1}

private def collect (a b : A) : Code A := joinN a (joinN b stop)
private def pair (P Q : Fml A) (r : A → A → Code A) : Code A :=
  forkN P P stop fun a => forkN Q Q stop fun b => r a b

private theorem smulJoin (π : FinPerm A) (a : A) (r : Code A) :
    π • joinN a r = joinN (π • a) (π • r) :=
  (Tree.smul_node_mk (S := Sg A) π (.inr .join) a _).trans
    (node_congr rfl fun _ => rfl)

private theorem smulCollect (π : FinPerm A) (a b : A) :
    π • collect a b = collect (π • a) (π • b) := by
  have he : π • (stop : Code A) = stop := Machine.stopTree_supports ∅ π (by simp)
  rw [collect, smulJoin, smulJoin, he, collect]

private theorem supportedPair {D : Finset A} {P Q : Fml A} {r : A → A → Code A}
    (hP : Supports (↑D : Set A) P) (hQ : Supports (↑D : Set A) Q)
    (hr : ∀ (π : FinPerm A) a b, π • r a b = r (π • a) (π • b)) :
    Supports (↑D : Set A) (pair P Q r) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := Sg A) π (.inr .fork) (P, P) _).trans ?_
  refine node_congr (Prod.ext (hP π hπ) (hP π hπ)) fun i => ?_
  rcases i with a | u
  · refine (Tree.smul_node_mk (S := Sg A) π (.inr .fork) (Q, Q) _).trans ?_
    refine node_congr (Prod.ext (hQ π hπ) (hQ π hπ)) fun j => ?_
    rcases j with b | v
    · change π • r (π⁻¹ • a) (π⁻¹ • b) = r a b
      rw [hr, smul_inv_smul, smul_inv_smul]
    · exact Machine.stopTree_supports _ π hπ
  · exact Machine.stopTree_supports _ π hπ

private theorem supportedParent {D : Finset A} {P : Fml A} {r : A → Code A}
    (hs : Supports (↑D : Set A) (forkN P P stop r)) (a : A) :
    Supports (↑(insert a D) : Set A) (r a) :=
  Tree.supports_sub_of_supports hs (Finset.subset_insert a D) (r := Sum.inl a)
    (fun _ hπ => congrArg Sum.inl (hπ a (Finset.mem_insert_self a D)))

-- When each child stops with its own part, the parent has exactly the two handles.
private theorem pairValid {D : Finset A} {P Q R : Fml A} {r : A → A → Code A}
    (hs : Supports (↑D : Set A) (pair P Q r)) {pc qc p : Own A}
    (hp : pc ∈ P.sem) (hq : qc ∈ Q.sem) (hj : Join pc qc p)
    (hr : ∀ (D' : Finset A) a b p', Supports (↑D' : Set A) (r a b) →
      Join (hdl (Heap A) a P) (hdl (Heap A) b Q) p' →
      (modelD16 A).Mt.SafeDRev (thrD16 A).sem (fun _ => Set.univ) (fun _ => R.sem) D' (r a b) p') :
    ValidRuns (modelD16 A).Mt (thrD16 A).sem (fun _ => Set.univ) (fun _ => R.sem)
      D (pair P Q r) p := by
  apply Machine.SafeDRev.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  refine Machine.safeD_forkRev hs (thr_preciseD16 P) hp hj fun a _ => ?_
  refine ⟨Machine.safeD_stopRev (Machine.stopTree_supports _) hp, fun p' ha => ?_⟩
  have hs' := supportedParent hs a
  refine Machine.safeD_forkRev hs' (thr_preciseD16 Q) hq ha fun b _ => ?_
  exact ⟨Machine.safeD_stopRev (Machine.stopTree_supports _) hq, fun p'' hb =>
    hr _ a b p'' (supportedParent hs' b) hb⟩

private theorem collectSafe (P : Fml A) (D : Finset A) (a b : A) (p : Own A)
    (hs : Supports (↑D : Set A) (collect a b))
    (hj : Join (hdl (Heap A) a P) (hdl (Heap A) b empF) p) :
    (modelD16 A).Mt.SafeDRev (thrD16 A).sem (fun _ => Set.univ) (fun _ => P.sem)
      D (collect a b) p := by
  refine Machine.safeD_joinRev hs (join_comm hj) fun u hu _ hj' => ?_
  have hs' : Supports (↑(D ∪ supp u) : Set A) (joinN b (stop : Code A)) :=
    Tree.supports_sub_of_supports hs Finset.subset_union_left (r := .unit) (fun _ _ => rfl)
  refine Machine.safeD_joinRev hs' (join_comm hj') fun v hv p' he => ?_
  obtain rfl : v = emp := Body.mem_sem_emp.1 hv
  obtain rfl : p' = u := join_func he (join_emp _)
  exact Machine.safeD_stopRev (Machine.stopTree_supports _) hu

private def forward (P : Fml A) := pair P empF collect
private def reverse (P : Fml A) := pair empF P (fun b a => collect a b)

private theorem swap {D : Finset A} {P : Fml A} {p : Own A}
    (hP : Supports (↑D : Set A) P) (hp : p ∈ P.sem) :
    EquivR (modelD16 A).Mt (thrD16 A).sem (fun _ => P.sem) D (forward P) (reverse P) p := by
  have hQ : Supports (↑D : Set A) (empF : Fml A) := fun _ _ => rfl
  have hq : emp ∈ (empF : Fml A).sem := Body.mem_sem_emp.2 rfl
  exact SC.Pool.EquivR.fork_fork_runs Heap.w1 (ModelD16.mt_equivariant equivariantD16)
    (thrD16 A).sem_smul
    (pairValid (supportedPair hP hQ smulCollect) hp hq (join_emp _) (collectSafe _))
    (pairValid (supportedPair hQ hP (fun π b a => smulCollect π a b)) hq hp (join_comm (join_emp _))
      (fun D' b a p hs hj => collectSafe _ D' a b p hs (join_comm hj)))

private abbrev M (A : Type) [DecidableEq A] [Infinite A] := (modelD16 A).Mt
private abbrev E (A : Type) [DecidableEq A] [Infinite A] := Pool.Env.still PUnit.{1} (emp : Own A)
private abbrev C (A : Type) [DecidableEq A] [Infinite A] :=
  Cfg A (modelD16 A).sig (Heap A) (Fml A) PUnit.{1}

variable {D : Finset A} {T : Tbl A (Heap A) (Fml A)} {t : A} {p : Own A} {R P : Fml A}

private theorem ownsAtStop {σ : C A} (hG : Sound (M A) Fml.sem (E A) (D, σ, .unit))
    (ht : σ.pool.val t = some (stop, p)) (htok : σ.tok.val t = some P) : p ∈ P.sem := by
  obtain ⟨Q, hQ, hm⟩ := not_thrFault_stop (hG.thread ht).1
  exact Option.some.inj (hQ.symm.trans htok) ▸ hm

-- Schedule a child immediately after its fork. The parent then sees a stopped table entry.
private theorem dispatch {r : A → Code A}
    (hG : Sound (M A) Fml.sem (E A) (D, Cfg.one T t (forkN P P stop r) p (some R), .unit)) :
    ∃ D' a pc pp, T.th.val a = none ∧ (sys (M A) Fml.sem (E A)).Reach
      (D, Cfg.one T t (forkN P P stop r) p (some R), .unit)
      (D', Cfg.one (T.thIns a (P, .stopped pc)) t (r a) pp (some R), .unit) := by
  let σ : C A := Cfg.one T t (forkN P P stop r) p (some R)
  have ht : σ.pool.val t = some (forkN P P stop r, p) := FMap.val_single_self _ _
  obtain ⟨z, hF⟩ := hG.here.fits
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (insert t ((D ∪ supp z.1) ∪ T.th.dom ∪ z.2.2.2.dom))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha
  obtain ⟨hat, ⟨⟨hD, hz⟩, he⟩, hrun⟩ := ha
  have hth := FMap.not_mem_dom_iff.1 he
  obtain ⟨pc, pp, hs⟩ := step_fork hF ht (hG.thread ht).1
    (show a ∉ {t} by simpa using hat) (Finset.notMem_empty _) hth hrun
  let τ := ((((σ.setThr a stop pc).withTbl (T.thIns a (P, .running))).setThr t (r a) pp).setTok a P)
  have e : (sys (M A) Fml.sem (E A)).step (D, σ, .unit) (D ∪ {a} ∪ supp z.1, τ, .unit) :=
    EStep.mk hF hs (Finset.disjoint_singleton_left.2 (by simp [hD, hz]))
  have hc : τ.pool.val a = some (stop, pc) :=
    (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _)
  have htok : τ.tok.val a = some P := FMap.val_insert_self _ _ _
  have hm := ownsAtStop (hG.step e) hc htok
  obtain ⟨_, hF'⟩ := (hG.step e).here.fits
  have es := EStep.mk (D := D ∪ {a} ∪ supp z.1) hF'
    (Step.stop (M := M A) hc htok (FMap.val_insert_self _ _ _) hm)
    (Finset.disjoint_empty_left _)
  have heq : (((τ.withTbl (τ.toTbl.thIns a (P, .stopped pc))).dropThr a).dropTok a) =
      Cfg.one (T.thIns a (P, .stopped pc)) t (r a) pp (some R) := by
    simp only [τ, σ, Cfg.one, Cfg.withTbl, Cfg.setThr, Cfg.setTok, Cfg.dropThr, Cfg.dropTok,
      Tbl.thIns, tokOne, FMap.insert_insert]
    congr 1 <;> apply FMap.ext_val <;> funext x <;>
      by_cases h : x = a <;> by_cases h' : x = t <;> simp [h, h', hat, Ne.symm hat]
  rw [heq] at es
  exact ⟨_, a, pc, pp, hth, (Sys.Reach.step e).trans (Sys.Reach.step es)⟩

private theorem reclaim {a : A} {pc : Own A} {r : Code A} (ha : T.th.val a = some (P, .stopped pc))
    (hG : Sound (M A) Fml.sem (E A) (D, Cfg.one T t (joinN a r) p (some R), .unit)) :
    ∃ D' p', (sys (M A) Fml.sem (E A)).Reach (D, Cfg.one T t (joinN a r) p (some R), .unit)
      (D', Cfg.one (T.thDel a) t r p' (some R), .unit) := by
  obtain ⟨_, hF⟩ := hG.here.fits
  obtain ⟨p', hs⟩ := step_join hF (FMap.val_single_self _ _) (hG.thread (FMap.val_single_self _ _)).1 ha
  have e := EStep.mk (D := D) hF hs (Finset.disjoint_empty_left _)
  unfold Cfg.one at e
  rw [one_setThr] at e
  exact ⟨_, p', Sys.Reach.step e⟩

-- Each join removes its own child's table entry, even though the second is more recent.
private theorem schedule
    (hG : Sound (M A) Fml.sem (E A) (D, Cfg.one Tbl.nil t (forward P) p (some P), .unit)) :
    ∃ σf, Ends (M A) Fml.sem (E A) D (Cfg.one Tbl.nil t (forward P) p (some P)) .unit σf .unit ∧
      σf.rest ∈ P.sem := by
  obtain ⟨D₁, a, pa, p₁, ha, e₁⟩ := dispatch hG
  obtain ⟨D₂, b, pb, p₂, hb, e₂⟩ := dispatch (hG.reach e₁)
  have hba : b ≠ a := by rintro rfl; simp [Tbl.thIns] at hb
  have hr := e₁.trans e₂
  obtain ⟨D₃, p₃, e₃⟩ := reclaim
    ((FMap.val_insert_of_ne _ hba.symm _).trans (FMap.val_insert_self _ _ _)) (hG.reach hr)
  rw [Tbl.thDel_thIns_comm hba, Tbl.thDel_thIns_self, Tbl.thDel_of_none ha] at e₃
  have hr' := hr.trans e₃
  obtain ⟨D₄, p₄, e₄⟩ := reclaim (FMap.val_insert_self _ _ _) (hG.reach hr')
  rw [Tbl.thDel_thIns_self, Tbl.thDel_of_none (T := Tbl.nil) rfl] at e₄
  have hr'' := hr'.trans e₄
  have hlast := hG.reach hr''
  let σ : C A := Cfg.one Tbl.nil t stop p₄ (some P)
  have ht : σ.pool.val t = some (stop, p₄) := FMap.val_single_self _ _
  have htok : σ.tok.val t = some P := FMap.val_single_self _ _
  have hm := ownsAtStop hlast ht htok
  obtain ⟨_, hF⟩ := hlast.here.fits
  have e := EStep.mk (D := D₄) hF
    (Step.stopRest (M := M A) ht htok hm rfl (join_emp p₄)) (Finset.disjoint_empty_left _)
  refine ⟨_, ⟨?_, _, hr''.trans (Sys.Reach.step e)⟩, hm⟩
  change ({t} : Finset A).erase t = ∅
  simp

private def points (l : A) (n : ℕ) : Fml A := ⟨.pt l (.num n), 0⟩
private def initial (l : A) (n : ℕ) : Own A := statePart (Heap.single l (Val.num n))

-- With a run token for the parent, both orders end at the same pool with the original cell.
private theorem sameEnd (t l : A) (n : ℕ) :
    let P := points l n
    let p := initial l n
    ∃ D σf, σf.rest = p ∧
      Ends (M A) Fml.sem (E A) D (Cfg.one Tbl.nil t (forward P) p (some P)) .unit σf .unit ∧
      Ends (M A) Fml.sem (E A) D (Cfg.one Tbl.nil t (reverse P) p (some P)) .unit σf .unit := by
  intro P p
  let D : Finset A := insert t (supp p ∪ supp P)
  have hp : supp p ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hP : supp P ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have h := (swap (supports_iff_supp.2 hP) (show p ∈ P.sem from Body.mem_sem_pt.2 rfl)).1
  have hK : Start (E A) D Tbl.nil t p (some P) .unit :=
    ⟨Pool.Env.still_named (by rw [supp_emp]; exact Finset.empty_subset _), Finset.mem_insert_self _ _,
      Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩, hp,
      fun _ e => (Option.some.inj e) ▸ hP, fun _ _ => rfl⟩
  have hS : StopOk Fml.sem (fun _ => P.sem) (some P) := fun _ => Set.Subset.rfl
  have hF : Fits Fml.sem (Cfg.one Tbl.nil t (forward P) p (some P)) (emp : Own A) :=
    ⟨_, fitsAt_one (join_emp _)⟩
  obtain ⟨σf, he, hm⟩ := schedule (h.valid.valid Heap.w1 (Finset.Subset.refl _) hK hS hF).sound
  exact ⟨D, σf, Body.mem_sem_pt.1 hm, he,
    (h.poolLeR_one (E A) (Finset.Subset.refl _) hK hS hF).le.ends _ _ he⟩

end
end SSA.Std.ForkRunsExample
