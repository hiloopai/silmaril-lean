module

import Silmaril.SSA.KrishnaswamiForkRuns.Thms
import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
import Silmaril.SSA.RunCong.ThreadLaws.Trees.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-!
# Clients of Neel Krishnaswami's SC fork laws

The name checks import the independent tree laws too. The first example composes two
scheduling choices. The second uses Krishnaswami's heap example N5 to eliminate a fork
and recover the cell's value even though threadwise safety fails for that post.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/fork-scheduling-names.tsv"
  unless rows.size == 77 do throwError "Expected 76 declarations"
  let mut seen : NameHashSet := {}
  let rels := [`FJRel, `JFRel, `FSRel, `BFRel, `OneLd]
  for row in rows[1:] do
    let [src, dst, change, file] := row.splitOn "\t" | throwError "Malformed name table"
    let n := dst.toName
    let short := src.toName.replacePrefix `SSA.SC.Pool .anonymous
    let topic := file.toName.replacePrefix `SSA.SC.Thread .anonymous
    let kind := if rels.contains short || short == `OneLd.same then `Defs else `Thms
    let header := `Silmaril.SSA.KrishnaswamiForkRuns.Thread ++ topic ++ kind
    let owner := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let info ← getConstInfo n
    let edition := if change == "added" then `SSA.V4b3f8f5b.SC.Pool else `SSA.Ve04d168e.SC.Pool
    unless n == edition ++ short && owner == some header && !seen.contains n do
      throwError "Wrong name or owner for {src}"
    seen := seen.insert n
    match change with
    | "added" =>
      let sc ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent src.toName)
      let flat := `SSA.Pool ++ short
      let other ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent flat)
      unless sc == n do throwError "Wrong SC alias for {n}"
      if src.endsWith "_runs" then
        unless other == flat do throwError "Independent law shadowed at {flat}"
        let ty := info.type.getUsedConstantsAsSet
        unless ty.contains `SSA.Pool.ValidRuns && !ty.contains `SSA.Machine.SafeDRev do
          throwError "Expected validity premises at {n}"
      else
        unless other == n do throwError "Wrong alias at {flat}"
    | "reproved" =>
      let prev ← getConstInfo (`SSA.Pool ++ short.replacePrefix `LeS `LeSRev)
      unless info.levelParams == prev.levelParams && info.type == prev.type do
        throwError "Threadwise signature changed at {n}"
    | "revised" =>
      if rels.contains short then
        let ctor := if short == `FJRel then `start else if short == `JFRel then `mid
          else if short == `OneLd then `mk else `run
        let ty := (← getConstInfo (n ++ ctor)).type.getUsedConstantsAsSet
        unless ty.contains `SSA.Pool.Valid && !ty.contains `SSA.Machine.SafeDRev do
          throwError "Wrong pool invariant at {n}"
      else
        for r in rels do
          if info.type.getUsedConstantsAsSet.contains (`SSA.Pool ++ r) then
            throwError "Historical relation at {n}"
    | _ => throwError "Unknown change at {n}"

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

section Scheduling

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {P Q : Fml} {p : Part 𝔸 W Fml} {D : Finset 𝔸}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {c : Tree (thrSigF 𝔸 Fml S).R Y} {d : Tree (thrSigF 𝔸 Fml S).R Z}
  {r : Z → Tree (thrSigF 𝔸 Fml S).R X}

-- The same forked program admits two serializations. Charge totality to opposite shares.
example (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (s : Part 𝔸 W Fml), s ∈ sem φ → π • s ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hd : Tree.ChildStops d) (lc : Machine.Acts (M.LocalNode Fml) c)
    (ld : Machine.Acts (M.LocalNode Fml) d)
    (tc : ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ∃ lvl Qc Sc m O, M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (td : ∀ pc pp, pc ∈ sem P → Join pc pp p →
      ∃ lvl Qd Sd m O, M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (early : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (serial : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p)
    (late : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c (r x))) p) :
    EquivR M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c (r x))) p := by
  have first := SC.Pool.EquivR.fork_first_runs hW hE hI hP hsem hnb hd lc tc early serial
  have past := V4b3f8f5b.SC.Pool.EquivR.fork_past_runs
    (cc := Tree.bind c fun _ => stopN κs) (r := fun a x => joinN a (r x))
    hW hE hI hP hsem hnb ld td early late
  exact first.symm.trans past

end Scheduling

namespace Std

open Ref

variable {A : Type} [DecidableEq A] [Infinite A]

-- A stopped child hands the cell back unchanged. Threadwise safety at the exact post
-- would also have to accept an arbitrary value in the returned cell.
example (l : A) (D : Finset A) (hl : l ∈ D) :
    let p := statePart (Heap.single l (Val.num 0))
    EquivR (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D (n5 l) (readRet l) p ∧
    ValidRuns (modelD16 A).Mt (thrD16 A).sem (n5Post l) (fun _ => ∅) D (readRet l) p ∧
    (modelD16 A).Mt.step ⟨.inl SEOpD16.read, l⟩ p.1 ≠ none ∧
    ¬ (modelD16 A).Mt.SafeDRev (thrD16 A).sem (n5Post l) (fun _ => ∅) D (n5 l) p := by
  intro p
  have hv := n5_validRuns hl
  have hread : ValidRuns (modelD16 A).Mt (thrD16 A).sem (fun _ => Set.univ)
      (fun _ => ∅) D (readRet l) p :=
    (readRet_safeD hl (fun _ => trivial)).validRuns
      (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  have he : EquivR (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D (n5 l) (readRet l) p := by
    let c : Tree (thrSigF A (Fml A) (modelD16 A).sig).R PUnit.{1} := Tree.ret .unit
    have ec : Tree.bind c (fun _ => readRet l) = readRet l := Tree.ret_bind _ _
    rw [← ec]
    exact SC.Pool.EquivR.fork_join_runs Heap.w1 (ModelD16.mt_equivariant equivariantD16)
      (thrD16 A).sem_smul (Tree.childStops_ret _) (hv.conseq (fun _ _ _ => trivial)
        (fun _ => Set.Subset.rfl)) (ec.symm ▸ hread)
  have hpost := (he.validRuns_iff Heap.w1 (Post := n5Post l) (fun _ _ _ _ _ _ h => h)).1 hv
  let E := Pool.Env.still PUnit.{1} (emp : Part A (Heap A) (Fml A))
  have hk : Start E (D ∪ supp p) Tbl.nil l p none .unit :=
    ⟨Pool.Env.still_named (by rw [supp_emp]; exact Finset.empty_subset _),
      Finset.mem_union_left _ hl, Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩,
      Finset.subset_union_right, (fun _ e => nomatch e), fun _ _ => rfl⟩
  have hf : Fits (thrD16 A).sem (Cfg.one Tbl.nil l (readRet l) p none) (E.part .unit) :=
    ⟨_, fitsAt_one (join_emp _)⟩
  have hs := HasStart.of_start Finset.subset_union_left hk hf
  exact ⟨he, hpost, SC.Pool.ValidRuns.step_ne_none hs hpost, n5_not_safeD l D⟩

end Std
end SSA
